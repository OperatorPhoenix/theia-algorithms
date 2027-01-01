"""theia_algorithms.spoke -- Dynamic THEIA Studio Plugin (`entry_points(group='theia_dynamics.spokes')`)."""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from typing import Any

from theia_dynamics.core.spokes import (
    SpokeDemoSpec,
    SpokeDrawerSpec,
    SpokeManifest,
    SpokeRoute,
    TheiaSpoke,
)

from .demos import run_all_ten_family_demos


class AlgorithmsSpoke:
    """THEIA Algorithms & Idealized Hardware Spoke satisfying `TheiaSpoke` protocol."""

    @property
    def manifest(self) -> SpokeManifest:
        return SpokeManifest(
            spoke_id="algorithms",
            package_name="theia-algorithms",
            repo_name="theia-algorithms",
            display_name="THEIA Algorithms & Idealized Hardware",
            audience="Algorithms, coding theory, causal inference, control barriers & idealized analog/QEC hardware researchers",
            summary="10 certified positive-cone algorithm, coding, QEC, and Pelgrom families paired with independent exact oracles and 4-level hardware scoping.",
            version="0.1.4",
        )

    def presets(self) -> Mapping[str, dict[str, Any]]:
        return {}

    def guides(self) -> Mapping[str, dict[str, Any]]:
        return {}

    def demos(self) -> Sequence[SpokeDemoSpec]:
        return (
            SpokeDemoSpec(
                demo_id="all_ten_families",
                title="Ten-Family Certified Algorithms & Idealized Hardware Suite",
                audience="Researchers and verification engineers",
                plain_english_pitch="Runs all 10 algorithm, coding, QEC, and Pelgrom families against independent exact Fraction oracles and planted counterexamples.",
                lean_theorem_anchors=(
                    "TheiaAlgorithms.FlowAndRouting.c10a_01_ford_fulkerson_backpressured_mincut_and_blind_splitter_overflow",
                    "TheiaAlgorithms.CryoQECAndPelgrom.c9c_01_toric_xor4_zero_watt_cryogenic_stabilizer_and_homological_boundary_invariance",
                ),
                honest_limit="Quiescent zero-power identities are proved strictly at Level 1 (idealized G_off = 0 passive divider); no physical bench or cryo-cooler wattage is claimed.",
                preset_id="algorithms_ten_family_suite",
            ),
        )

    def routes(self) -> Sequence[SpokeRoute]:
        return (
            SpokeRoute(
                path="/api/spokes/algorithms/self_check",
                method="GET",
                handler=lambda _payload: run_all_ten_family_demos(),
                summary="Run all 10 certified algorithm & hardware families",
            ),
        )

    def drawers(self) -> Sequence[SpokeDrawerSpec]:
        return ()

    def run_self_check(self) -> dict[str, Any]:
        return run_all_ten_family_demos()


SPOKE: TheiaSpoke = AlgorithmsSpoke()


def get_spoke() -> TheiaSpoke:
    return SPOKE


__all__ = ["AlgorithmsSpoke", "SPOKE", "get_spoke"]
