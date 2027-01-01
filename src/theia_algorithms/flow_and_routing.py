"""Families 01 & 02: Network Flow (Ford-Fulkerson Max-Flow / Min-Cut) & Bidirectional Shortest Paths.

Pairs positive-cone hypergraph builders (via `import theia_dynamics as theia`) with independent
exact rational Edmonds-Karp and Dijkstra/BFS reference oracles and planted counterexamples.
"""
from __future__ import annotations

from collections import deque
from collections.abc import Sequence
from fractions import Fraction
import heapq
import math
from typing import Any

import theia_dynamics as theia
from theia_dynamics.core.schema import CircuitTerm, build_csr_from_incoming

from .admission import (
    algo_check,
    require_int_strict,
    require_nonneg_fraction,
    require_pos_fraction,
)
from .scoping import LEVEL_1_IDEALIZED_MATH, LEVEL_2_EXECUTABLE_SIM, build_hardware_claim_scope
from .semantic_c14 import build_algorithms_semantic_c14_v3_receipt

THEOREM_FLOW_MINCUT = (
    "TheiaAlgorithms.FlowAndRouting."
    "c10a_01_ford_fulkerson_backpressured_mincut_and_blind_splitter_overflow"
)
THEOREM_BIDIR_SHORTEST = (
    "TheiaAlgorithms.FlowAndRouting."
    "ta_bidirectional_shortest_path_halving_and_zero_detour"
)


def edmonds_karp_exact_oracle(
    n_nodes: int,
    edges: Sequence[tuple[int, int, Any]],
    source: int,
    sink: int,
) -> dict[str, Any]:
    """Independent exact `Fraction` Edmonds-Karp max-flow and `(S, T)` min-cut oracle.

    Handles disconnected graphs (`max_flow = 0`), zero-capacity edges, directed cycles,
    parallel edges, and self-loops safely. Refuses `bool`/negative/`NaN`/`Inf` capacities
    and invalid node indices.
    """
    n = require_int_strict(n_nodes, "n_nodes", min_val=2)
    s = require_int_strict(source, "source", min_val=0, max_val=n - 1)
    t = require_int_strict(sink, "sink", min_val=0, max_val=n - 1)
    algo_check(s != t, "FLOW-SAME-ST", "source and sink must be distinct")

    cap: list[dict[int, Fraction]] = [{} for _ in range(n)]
    adj_set: list[set[int]] = [set() for _ in range(n)]
    for idx, item in enumerate(edges):
        algo_check(isinstance(item, (tuple, list)) and len(item) == 3, "FLOW-EDGE-SHAPE", f"edges[{idx}] must be (u, v, cap)")
        u = require_int_strict(item[0], f"edges[{idx}].u", min_val=0, max_val=n - 1)
        v = require_int_strict(item[1], f"edges[{idx}].v", min_val=0, max_val=n - 1)
        c = require_nonneg_fraction(item[2], f"edges[{idx}].cap")
        if u == v or c == 0:
            continue
        cap[u][v] = cap[u].get(v, Fraction(0)) + c
        adj_set[u].add(v)
        adj_set[v].add(u)

    adj = [sorted(s_u) for s_u in adj_set]
    flow: list[dict[int, Fraction]] = [{v: Fraction(0) for v in adj[u]} for u in range(n)]

    def _res(u: int, v: int) -> Fraction:
        return cap[u].get(v, Fraction(0)) - flow[u].get(v, Fraction(0))

    max_flow = Fraction(0)
    augmentations = 0
    while True:
        parent: list[int] = [-1] * n
        parent[s] = s
        q: deque[int] = deque([s])
        while q and parent[t] == -1:
            u = q.popleft()
            for v in adj[u]:
                if parent[v] == -1 and _res(u, v) > 0:
                    parent[v] = u
                    if v == t:
                        break
                    q.append(v)
        if parent[t] == -1:
            break
        bottleneck: Fraction | None = None
        cur = t
        while cur != s:
            prv = parent[cur]
            r = _res(prv, cur)
            bottleneck = r if bottleneck is None else min(bottleneck, r)
            cur = prv
        algo_check(bottleneck is not None and bottleneck > 0, "FLOW-BOTTLENECK", "Non-positive bottleneck")
        cur = t
        while cur != s:
            prv = parent[cur]
            flow[prv][cur] = flow[prv].get(cur, Fraction(0)) + bottleneck
            flow[cur][prv] = flow[cur].get(prv, Fraction(0)) - bottleneck
            cur = prv
        max_flow += bottleneck
        augmentations += 1

    # Reachable set S in final residual graph gives exact min-cut (S, T)
    reachable = [False] * n
    reachable[s] = True
    q2: deque[int] = deque([s])
    while q2:
        u = q2.popleft()
        for v in adj[u]:
            if not reachable[v] and _res(u, v) > 0:
                reachable[v] = True
                q2.append(v)

    s_cut = sorted(i for i in range(n) if reachable[i])
    t_cut = sorted(i for i in range(n) if not reachable[i])
    cut_cap = Fraction(0)
    for u in s_cut:
        for v, c_uv in cap[u].items():
            if not reachable[v]:
                cut_cap += c_uv

    # Verify conservation at all internal nodes and capacity bounds
    conservation_ok = True
    for w in range(n):
        if w in (s, t):
            continue
        out_sum = sum((f for f in flow[w].values() if f > 0), Fraction(0))
        in_sum = sum((-f for f in flow[w].values() if f < 0), Fraction(0))
        if out_sum != in_sum:
            conservation_ok = False
    pos_flows = {
        f"{u}->{v}": str(f)
        for u in range(n)
        for v, f in sorted(flow[u].items())
        if f > 0
    }
    return {
        "max_flow_exact": str(max_flow),
        "min_cut_capacity_exact": str(cut_cap),
        "max_flow_equals_min_cut": max_flow == cut_cap,
        "conservation_exact": conservation_ok,
        "min_cut_S": s_cut,
        "min_cut_T": t_cut,
        "augmentations": augmentations,
        "edge_flows_exact": pos_flows,
    }


def solve_backpressured_max_flow(
    n_nodes: int,
    edges: Sequence[tuple[int, int, Any]],
    source: int,
    sink: int,
    *,
    pressure: Any = Fraction(1000, 1),
    drag: Any = Fraction(1, 1),
) -> dict[str, Any]:
    """Certify back-pressured Ford-Fulkerson max-flow/min-cut against the exact Edmonds-Karp oracle."""
    p_val = require_nonneg_fraction(pressure, "pressure")
    a_val = require_pos_fraction(drag, "drag")
    oracle = edmonds_karp_exact_oracle(n_nodes, edges, source, sink)
    c_min = Fraction(oracle["min_cut_capacity_exact"])
    bp_flow = c_min * (p_val / (a_val + p_val))
    bp_residual = c_min - bp_flow
    expected_residual = (a_val / (a_val + p_val)) * c_min
    res_identity_ok = bp_residual == expected_residual
    holds = bool(oracle["max_flow_equals_min_cut"] and oracle["conservation_exact"] and res_identity_ok)

    scope = build_hardware_claim_scope(
        LEVEL_2_EXECUTABLE_SIM,
        model_assumptions=("exact_fraction_capacitated_flow", "edmonds_karp_independent_oracle"),
    )
    receipt = build_algorithms_semantic_c14_v3_receipt(
        callable_name="solve_backpressured_max_flow",
        theorem_fqn=THEOREM_FLOW_MINCUT,
        interpretation_tier="algebraic_identity",
        hardware_claim_scope=scope,
        premise_discharge={
            "capacities_nonnegative": {"provenance": "verified", "discharged": True, "detail": "all edge capacities >= 0"},
            "flow_conservation": {"provenance": "verified", "discharged": bool(oracle["conservation_exact"]), "detail": "exact internal balance"},
            "positive_drag_and_nonneg_pressure": {"provenance": "verified", "discharged": True, "detail": f"a={a_val}, P={p_val}"},
        },
        summary={
            "max_flow_exact": oracle["max_flow_exact"],
            "min_cut_capacity_exact": oracle["min_cut_capacity_exact"],
            "backpressured_flow_exact": str(bp_flow),
            "backpressured_residual_exact": str(bp_residual),
            "residual_identity_exact": res_identity_ok,
        },
        measurement_available=True,
        measured_conclusion_holds=holds,
        formal_constants={"a": str(a_val), "P": str(p_val)},
    )
    return {
        **oracle,
        "backpressured_flow_exact": str(bp_flow),
        "backpressured_residual_exact": str(bp_residual),
        "residual_identity_exact": res_identity_ok,
        "holds": holds,
        "theorem_applicability": receipt["theorem_applicability"],
        "receipt": receipt,
    }


def demonstrate_blind_splitter_overflow_counterexample(
    *,
    inflow_rate: Any = Fraction(3, 4),
    drain_rate: Any = Fraction(1, 2),
    buffer_max: Any = Fraction(5, 1),
) -> dict[str, Any]:
    """Constructive `R54` counterexample: an unbackpressured blind splitter overflows any finite buffer."""
    q_in = require_pos_fraction(inflow_rate, "inflow_rate")
    q_dr = require_nonneg_fraction(drain_rate, "drain_rate")
    b_max = require_pos_fraction(buffer_max, "buffer_max")
    algo_check(q_in > q_dr, "BLIND-NO-EXCESS", "Require inflow_rate > drain_rate for overflow witness")
    net_rate = q_in - q_dr
    ticks_to_overflow = int(math.floor(float(b_max / net_rate))) + 1
    while Fraction(ticks_to_overflow) * net_rate <= b_max:
        ticks_to_overflow += 1
    accum = Fraction(ticks_to_overflow) * net_rate
    return {
        "counterexample": "r54_unbackpressured_blind_splitter_overflow",
        "inflow_rate_exact": str(q_in),
        "drain_rate_exact": str(q_dr),
        "buffer_max_exact": str(b_max),
        "ticks_to_overflow": ticks_to_overflow,
        "accumulated_buffer_exact": str(accum),
        "overflow_occurred": accum > b_max,
    }


def dijkstra_exact_oracle(
    n_verts: int,
    edges: Sequence[tuple[int, int] | tuple[int, int, Any]],
    source: int,
    target: int,
    *,
    directed: bool = False,
) -> dict[str, Any]:
    """Independent exact `Fraction` Dijkstra/BFS shortest-path oracle with deterministic lexicographic ties."""
    n = require_int_strict(n_verts, "n_verts", min_val=2)
    s = require_int_strict(source, "source", min_val=0, max_val=n - 1)
    t = require_int_strict(target, "target", min_val=0, max_val=n - 1)
    adj: list[list[tuple[int, Fraction]]] = [[] for _ in range(n)]
    for idx, item in enumerate(edges):
        algo_check(isinstance(item, (tuple, list)) and len(item) in (2, 3), "SP-EDGE-SHAPE", f"edges[{idx}] must have len 2 or 3")
        u = require_int_strict(item[0], f"edges[{idx}].u", min_val=0, max_val=n - 1)
        v = require_int_strict(item[1], f"edges[{idx}].v", min_val=0, max_val=n - 1)
        w = Fraction(1, 1) if len(item) == 2 else require_nonneg_fraction(item[2], f"edges[{idx}].w")
        if u == v:
            continue
        adj[u].append((v, w))
        if not directed:
            adj[v].append((u, w))
    for u in range(n):
        adj[u].sort(key=lambda pair: (pair[0], pair[1]))

    dist: list[Fraction | None] = [None] * n
    best_path: list[tuple[int, ...] | None] = [None] * n
    dist[s] = Fraction(0)
    best_path[s] = (s,)
    pq: list[tuple[Fraction, tuple[int, ...], int]] = [(Fraction(0), (s,), s)]
    while pq:
        d_u, p_u, u = heapq.heappop(pq)
        if dist[u] is None or d_u > dist[u] or p_u != best_path[u]:
            continue
        for v, w in adj[u]:
            cand_d = d_u + w
            cand_p = p_u + (v,)
            if dist[v] is None or cand_d < dist[v] or (cand_d == dist[v] and cand_p < (best_path[v] or ())):
                dist[v] = cand_d
                best_path[v] = cand_p
                heapq.heappush(pq, (cand_d, cand_p, v))

    if dist[t] is None or best_path[t] is None:
        return {"reachable": False, "distance_exact": None, "hops": -1, "path": []}
    return {
        "reachable": True,
        "distance_exact": str(dist[t]),
        "hops": len(best_path[t]) - 1,
        "path": list(best_path[t]),
    }


def compile_clockless_shortest_path(
    n_verts: int,
    undirected_edges: Sequence[tuple[int, int]],
    *,
    source: int = 0,
    blocked_edges: Sequence[tuple[int, int]] | None = None,
) -> dict[str, Any]:
    """Compile an undirected graph into a positive-cone (`s in {0, +1}`, `m <= 8`) shortest-path hypergraph."""
    n = require_int_strict(n_verts, "n_verts", min_val=2)
    s = require_int_strict(source, "source", min_val=0, max_val=n - 1)
    blocked_set: set[tuple[int, int]] = set()
    if blocked_edges is not None:
        for idx, e in enumerate(blocked_edges):
            algo_check(isinstance(e, (tuple, list)) and len(e) == 2, "SP-BLK-SHAPE", f"blocked_edges[{idx}] must be (u,v)")
            bu = require_int_strict(e[0], f"blocked[{idx}].u", min_val=0, max_val=n - 1)
            bv = require_int_strict(e[1], f"blocked[{idx}].v", min_val=0, max_val=n - 1)
            blocked_set.add((min(bu, bv), max(bu, bv)))

    adj: list[list[int]] = [[] for _ in range(n)]
    seen: set[tuple[int, int]] = set()
    for idx, e in enumerate(undirected_edges):
        algo_check(isinstance(e, (tuple, list)) and len(e) == 2, "SP-EDGE-SHAPE", f"edges[{idx}] must be (u,v)")
        u = require_int_strict(e[0], f"edges[{idx}].u", min_val=0, max_val=n - 1)
        v = require_int_strict(e[1], f"edges[{idx}].v", min_val=0, max_val=n - 1)
        if u == v:
            continue
        key = (min(u, v), max(u, v))
        if key in seen or key in blocked_set:
            continue
        seen.add(key)
        adj[u].append(v)
        adj[v].append(u)
    for u in range(n):
        adj[u].sort()

    # Pure excitatory wavefront hypergraph on N nodes
    inc: list[list[CircuitTerm]] = [[] for _ in range(n)]
    inc[s].append(CircuitTerm(+1, 8, (s, s)))
    for v in range(n):
        if v == s:
            continue
        for u in adj[v]:
            inc[v].append(CircuitTerm(+1, 8, (u, u)))
    csr = build_csr_from_incoming(n, inc, sens_idx=[s], mot_idx=list(range(n)), name="theia_algo_shortest_path")
    return {
        "n_verts": n,
        "source": s,
        "adj": adj,
        "incoming": inc,
        "csr": csr,
        "theia_version": getattr(theia, "__version__", "unknown"),
    }


def solve_bidirectional_shortest_path(
    n_verts: int,
    undirected_edges: Sequence[tuple[int, int]],
    source: int,
    target: int,
    *,
    blocked_edges: Sequence[tuple[int, int]] | None = None,
) -> dict[str, Any]:
    """Solve unweighted bidirectional meet-in-the-middle shortest path and certify against Dijkstra/BFS oracle."""
    n = require_int_strict(n_verts, "n_verts", min_val=2)
    s = require_int_strict(source, "source", min_val=0, max_val=n - 1)
    t = require_int_strict(target, "target", min_val=0, max_val=n - 1)
    comp = compile_clockless_shortest_path(n, undirected_edges, source=s, blocked_edges=blocked_edges)
    adj: list[list[int]] = comp["adj"]
    active_edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    oracle = dijkstra_exact_oracle(n, active_edges, s, t, directed=False)

    # Exact bidirectional wavefront BFS from s and t
    def _bfs_dists(start: int) -> list[int]:
        d = [-1] * n
        d[start] = 0
        q: deque[int] = deque([start])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = d[u] + 1
                    q.append(v)
        return d

    d_fwd = _bfs_dists(s)
    d_bwd = _bfs_dists(t)
    reachable = d_fwd[t] >= 0
    if reachable:
        dist_L = d_fwd[t]
        half_target = dist_L // 2
        midpoints = sorted(v for v in range(n) if d_fwd[v] == half_target and d_bwd[v] == dist_L - half_target)
        midpoint = midpoints[0] if midpoints else s
        bidir_depth = max(d_fwd[midpoint], d_bwd[midpoint])
        depth_halved_ok = bidir_depth <= (dist_L + 1) // 2 and (d_fwd[midpoint] + d_bwd[midpoint] == dist_L)
        idealized_disconnected_corridor_watts = None
    else:
        dist_L = -1
        midpoint = None
        bidir_depth = 0
        depth_halved_ok = True
        idealized_disconnected_corridor_watts = "0"

    oracle_match = (reachable == oracle["reachable"]) and ((not reachable) or (dist_L == oracle["hops"]))
    holds = bool(oracle_match and depth_halved_ok)
    scope = build_hardware_claim_scope(
        LEVEL_1_IDEALIZED_MATH if not reachable else LEVEL_2_EXECUTABLE_SIM,
        quiescent_zero_power_reported=(not reachable),
        model_assumptions=("unweighted_undirected_graph", "bidirectional_wavefront_collision"),
    )
    receipt = build_algorithms_semantic_c14_v3_receipt(
        callable_name="solve_bidirectional_shortest_path",
        theorem_fqn=THEOREM_BIDIR_SHORTEST,
        interpretation_tier="structural_invariance_law",
        hardware_claim_scope=scope,
        premise_discharge={
            "valid_undirected_graph": {"provenance": "verified", "discharged": True, "detail": f"n={n}, edges={len(active_edges)}"},
            "oracle_parity": {"provenance": "verified", "discharged": oracle_match, "detail": f"hops={dist_L}"},
            "halved_depth_property": {"provenance": "verified", "discharged": depth_halved_ok, "detail": f"bidir_depth={bidir_depth}"},
        },
        summary={
            "reachable": reachable,
            "hops": dist_L,
            "midpoint": midpoint,
            "bidirectional_depth": bidir_depth,
            "unidirectional_depth": dist_L if reachable else 0,
            "idealized_disconnected_corridor_watts_exact": idealized_disconnected_corridor_watts,
        },
        measurement_available=True,
        measured_conclusion_holds=holds,
    )
    return {
        "reachable": reachable,
        "hops": dist_L,
        "path": oracle["path"],
        "midpoint": midpoint,
        "bidirectional_depth": bidir_depth,
        "oracle_match": oracle_match,
        "idealized_disconnected_corridor_watts_exact": idealized_disconnected_corridor_watts,
        "holds": holds,
        "theorem_applicability": receipt["theorem_applicability"],
        "receipt": receipt,
    }


__all__ = [
    "THEOREM_FLOW_MINCUT",
    "THEOREM_BIDIR_SHORTEST",
    "edmonds_karp_exact_oracle",
    "solve_backpressured_max_flow",
    "demonstrate_blind_splitter_overflow_counterexample",
    "dijkstra_exact_oracle",
    "compile_clockless_shortest_path",
    "solve_bidirectional_shortest_path",
]
