"""Semantic C14 v3 Applicability & Evidence-Fidelity Envelope for `theia-algorithms` (`v0.1.0`).

Zero evidence mutation (`A2` invariant), fail-closed premise/overclaim/hardware-scope verification,
and SHA-256 tamper protection.
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from fractions import Fraction
import hashlib
import json
import re
from typing import Any

from .admission import algo_check
from .scoping import ALLOWED_CLAIMED_LEVELS, LEVEL_1_IDEALIZED_MATH, LEVEL_4_PHYSICAL_BENCH

SEMANTIC_C14_V3_SCHEMA: str = "open-library-semantic-c14/v3"

VALID_PROVENANCE_CLASSES: frozenset[str] = frozenset({
    "verified",
    "inherited",
    "assumed",
    "unresolved",
})

VALID_INTERPRETATION_TIERS: frozenset[str] = frozenset({
    "algebraic_identity",
    "structural_invariance_law",
    "compositional_algebra_law",
    "geometric_radius_bound",
    "probabilistic_law",
    "filtrated_martingale_law",
    "domain_risk_bound",
    "empirical_statistical_claim",
})

ALLOWED_THEOREM_PREFIXES: tuple[str, ...] = (
    "TheiaAlgorithms.",
    "Theia.",
    "Arche.",
)

ALGEBRAIC_OVERCLAIM_PATTERNS: tuple[re.Pattern[str], ...] = (
    re.compile(r"\bprobabilistic\s+variance\b", re.I),
    re.compile(r"\bdoob\s+martingale\b", re.I),
    re.compile(r"\bgeneralization\s+bound\b", re.I),
    re.compile(r"\bempirical\s+accuracy\b", re.I),
    re.compile(r"\bstatistical\s+significance\b", re.I),
    re.compile(r"\bVar\s*\("),
)

PHYSICAL_HARDWARE_OVERCLAIM_PATTERNS: tuple[re.Pattern[str], ...] = (
    re.compile(r"\bphysical\s+bench\s+measurement\b", re.I),
    re.compile(r"\bzero\s+cryo[- ]?cooler\s+power\b", re.I),
    re.compile(r"\b0\.0\s*W\s+(?:physical\s+)?cryo[- ]?cooler\b", re.I),
    re.compile(r"\bzero\s+physical\s+cmos\b", re.I),
    re.compile(r"\bzero\s+cmos\s+leakage\b", re.I),
    re.compile(r"\bzero\s+(?:cmos\s+)?subthreshold\s+leakage\b", re.I),
    re.compile(r"\bfabricated\s+silicon\s+(?:measured|bench)\b", re.I),
)

ALGEBRAIC_FORBIDDEN_SUMMARY_KEYS: frozenset[str] = frozenset({
    "var_total",
    "centered_var_total",
    "p_value",
    "generalization_error_bound",
    "physical_bench_watts",
})


def _iter_keys_and_strings(obj: Any) -> tuple[list[str], list[str]]:
    keys: list[str] = []
    strings: list[str] = []
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            ks = str(k)
            keys.append(ks)
            ck, cs = _iter_keys_and_strings(v)
            keys.extend(ck)
            strings.extend(cs)
    elif isinstance(obj, (list, tuple)):
        for item in obj:
            ck, cs = _iter_keys_and_strings(item)
            keys.extend(ck)
            strings.extend(cs)
    elif isinstance(obj, str):
        strings.append(obj)
    return keys, strings


def _check_hardware_scope_strict(scope: Any) -> None:
    algo_check(isinstance(scope, Mapping), "ALGO-C14-SCOPE", f"hardware_claim_scope must be Mapping, got {type(scope).__name__}")
    algo_check(
        scope.get("level") in ALLOWED_CLAIMED_LEVELS and scope.get("level") != LEVEL_4_PHYSICAL_BENCH,
        "ALGO-C14-SCOPE",
        f"Invalid or Level-4 hardware_claim_scope level: {scope.get('level')!r}",
    )
    algo_check(
        scope.get("physical_bench_measured") is False,
        "ALGO-C14-SCOPE",
        f"physical_bench_measured must be strict False, got {scope.get('physical_bench_measured')!r}",
    )
    algo_check(
        scope.get("cmos_subthreshold_or_cryo_cooler_zero_claimed") is False,
        "ALGO-C14-SCOPE",
        "cmos_subthreshold_or_cryo_cooler_zero_claimed must be strict False",
    )
    algo_check(
        scope.get("physical_bench_claim") == "none_claimed",
        "ALGO-C14-SCOPE",
        f"physical_bench_claim must be 'none_claimed', got {scope.get('physical_bench_claim')!r}",
    )
    if "zero_power_preconditions" in scope:
        algo_check(
            scope.get("zero_power_scope_level") == LEVEL_1_IDEALIZED_MATH,
            "ALGO-C14-ZERO-POWER-SCOPE",
            "Quiescent zero-power claims must be scoped to level_1_idealized_mathematical_model",
        )


def _check_overclaim_guards(tier: str, summary: Mapping[str, Any], notes: str) -> None:
    all_keys, all_strings = _iter_keys_and_strings(summary)
    all_texts = [str(notes)] + all_strings
    for txt in all_texts:
        for rx in PHYSICAL_HARDWARE_OVERCLAIM_PATTERNS:
            algo_check(not rx.search(txt), "ALGO-C14-PHYS-OVERCLAIM", f"Matched physical-power overclaim pattern {rx.pattern!r}")
    if tier in ("algebraic_identity", "structural_invariance_law", "compositional_algebra_law"):
        for k in all_keys:
            algo_check(
                k.lower() not in ALGEBRAIC_FORBIDDEN_SUMMARY_KEYS,
                "ALGO-C14-OVERCLAIM",
                f"{tier} cannot emit forbidden summary key {k!r}",
            )
        for txt in all_texts:
            for rx in ALGEBRAIC_OVERCLAIM_PATTERNS:
                algo_check(not rx.search(txt), "ALGO-C14-OVERCLAIM", f"Matched overclaim pattern {rx.pattern!r}")


def _canonical_sha256(payload: Mapping[str, Any]) -> str:
    body = {k: v for k, v in payload.items() if k != "receipt_sha256"}
    raw = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _normalize_value(v: Any) -> Any:
    if isinstance(v, Fraction):
        return str(v)
    if isinstance(v, tuple):
        return [_normalize_value(x) for x in v]
    if isinstance(v, list):
        return [_normalize_value(x) for x in v]
    if isinstance(v, Mapping):
        return {str(k): _normalize_value(val) for k, val in sorted(v.items(), key=lambda kv: str(kv[0]))}
    return v


def build_algorithms_semantic_c14_v3_receipt(
    *,
    callable_name: str,
    theorem_fqn: str,
    interpretation_tier: str,
    premise_discharge: Mapping[str, Mapping[str, Any]],
    summary: Mapping[str, Any],
    hardware_claim_scope: Mapping[str, Any],
    measurement_available: bool = True,
    measured_conclusion_holds: bool = True,
    formal_constants: Mapping[str, str] | None = None,
    required_interpretation_obligations: Sequence[str] = (),
    notes: str = "",
) -> dict[str, Any]:
    """Build and SHA-256-seal a Semantic `C14` v3 receipt for `theia-algorithms`."""
    algo_check(
        interpretation_tier in VALID_INTERPRETATION_TIERS,
        "ALGO-C14-TIER",
        f"Unknown interpretation_tier {interpretation_tier!r}",
    )
    algo_check(
        isinstance(theorem_fqn, str) and theorem_fqn.startswith(ALLOWED_THEOREM_PREFIXES) and "." in theorem_fqn,
        "ALGO-C14-FQN",
        f"Expected compiled TheiaAlgorithms/Theia/Arche theorem FQN, got {theorem_fqn!r}",
    )
    _check_hardware_scope_strict(hardware_claim_scope)
    algo_check(isinstance(summary, Mapping), "ALGO-C14-SUMMARY", "summary must be a Mapping")
    _check_overclaim_guards(interpretation_tier, summary, str(notes))

    algo_check(
        isinstance(premise_discharge, Mapping) and len(premise_discharge) >= 1,
        "ALGO-C14-EMPTY-PREM",
        "premise_discharge must be a non-empty Mapping (vacuous empty premises refused)",
    )
    norm_premises: dict[str, dict[str, Any]] = {}
    all_prem_ok = True
    for pname, pmeta in sorted(premise_discharge.items()):
        prov = str(pmeta.get("provenance", "unresolved"))
        algo_check(prov in VALID_PROVENANCE_CLASSES, "ALGO-C14-PROV", f"Invalid provenance {prov!r} on {pname!r}")
        discharged = bool(pmeta.get("discharged", False))
        if prov != "verified" or not discharged:
            all_prem_ok = False
        norm_premises[str(pname)] = {
            "provenance": prov,
            "discharged": discharged,
            "detail": str(pmeta.get("detail", "")),
        }

    meas_avail = bool(measurement_available)
    concl_ok = bool(measured_conclusion_holds)
    applicable = bool(all_prem_ok and meas_avail and concl_ok)
    if applicable:
        cert_status = "exact"
    elif not all_prem_ok or not meas_avail:
        cert_status = "bounded_incomplete" if concl_ok else "refuted"
    else:
        cert_status = "refuted"

    norm_summary = {str(k): _normalize_value(v) for k, v in sorted(summary.items())}
    env: dict[str, Any] = {
        "schema_version": SEMANTIC_C14_V3_SCHEMA,
        "package": "theia-algorithms",
        "callable": str(callable_name),
        "theorem_fqn": theorem_fqn,
        "theorem_module": theorem_fqn.rsplit(".", 1)[0],
        "interpretation_tier": interpretation_tier,
        "hardware_claim_scope": _normalize_value(hardware_claim_scope),
        "formal_constants": {str(k): str(v) for k, v in sorted((formal_constants or {}).items())},
        "required_interpretation_obligations": [str(x) for x in required_interpretation_obligations],
        "premise_discharge": norm_premises,
        "premises_verified": all_prem_ok,
        "measurement_available": meas_avail,
        "measured_conclusion_holds": concl_ok,
        "theorem_applicability": applicable,
        "holds": applicable,
        "certificate_status": cert_status,
        "summary": norm_summary,
        "notes": str(notes),
    }
    env["receipt_sha256"] = _canonical_sha256(env)
    return env


def verify_algorithms_semantic_c14_v3_receipt(receipt: Mapping[str, Any]) -> bool:
    """Fail-closed verifier for `theia-algorithms` Semantic `C14` v3 envelopes."""
    algo_check(isinstance(receipt, Mapping), "ALGO-C14-TYPE", "Receipt must be a mapping")
    algo_check(
        receipt.get("schema_version") == SEMANTIC_C14_V3_SCHEMA,
        "ALGO-C14-SCHEMA",
        f"Unexpected schema_version {receipt.get('schema_version')!r}",
    )
    algo_check(
        receipt.get("interpretation_tier") in VALID_INTERPRETATION_TIERS,
        "ALGO-C14-TIER",
        f"Invalid interpretation_tier {receipt.get('interpretation_tier')!r}",
    )
    fqn = receipt.get("theorem_fqn")
    algo_check(
        isinstance(fqn, str) and fqn.startswith(ALLOWED_THEOREM_PREFIXES) and "." in fqn,
        "ALGO-C14-FQN",
        f"Invalid theorem_fqn {fqn!r}",
    )
    expected_mod = fqn.rsplit(".", 1)[0]
    algo_check(
        receipt.get("theorem_module") == expected_mod,
        "ALGO-C14-MODULE",
        f"theorem_module={receipt.get('theorem_module')!r} != expected {expected_mod!r}",
    )
    _check_hardware_scope_strict(receipt.get("hardware_claim_scope"))
    expected_sha = _canonical_sha256(receipt)
    algo_check(
        receipt.get("receipt_sha256") == expected_sha,
        "ALGO-C14-SHA",
        f"Tampered receipt_sha256: {receipt.get('receipt_sha256')!r} != {expected_sha!r}",
    )
    premises = receipt.get("premise_discharge")
    algo_check(
        isinstance(premises, Mapping) and len(premises) >= 1,
        "ALGO-C14-EMPTY-PREM",
        "premise_discharge must be a non-empty Mapping",
    )
    tier = receipt.get("interpretation_tier")
    summary_map = receipt.get("summary")
    algo_check(isinstance(summary_map, Mapping), "ALGO-C14-SUMMARY", "Missing summary mapping")
    _check_overclaim_guards(str(tier), summary_map, str(receipt.get("notes", "")))
    for bfield in ("premises_verified", "measurement_available", "measured_conclusion_holds", "theorem_applicability", "holds"):
        algo_check(type(receipt.get(bfield)) is bool, "ALGO-C14-BOOL", f"{bfield} must be strict bool, got {receipt.get(bfield)!r}")
    all_prem_ok = True
    for pname, pmeta in premises.items():
        algo_check(isinstance(pmeta, Mapping), "ALGO-C14-PREM", f"Malformed premise {pname!r}")
        prov = pmeta.get("provenance")
        algo_check(prov in VALID_PROVENANCE_CLASSES, "ALGO-C14-PROV", f"Invalid provenance {prov!r}")
        algo_check(type(pmeta.get("discharged")) is bool, "ALGO-C14-PREM-BOOL", f"discharged on {pname!r} must be strict bool")
        if prov != "verified" or pmeta.get("discharged") is not True:
            all_prem_ok = False
    algo_check(
        receipt["premises_verified"] is all_prem_ok,
        "ALGO-C14-CONTRADICTION",
        "premises_verified contradicts premise_discharge",
    )
    meas_avail = receipt["measurement_available"]
    concl_ok = receipt["measured_conclusion_holds"]
    expected_app = bool(all_prem_ok and meas_avail and concl_ok)
    algo_check(
        receipt["theorem_applicability"] is expected_app and receipt["holds"] is expected_app,
        "ALGO-C14-CONTRADICTION",
        "holds/theorem_applicability contradicts verified premises and conclusion",
    )
    if expected_app:
        expected_status = "exact"
    elif (not all_prem_ok or not meas_avail) and concl_ok:
        expected_status = "bounded_incomplete"
    else:
        expected_status = "refuted"
    algo_check(
        receipt.get("certificate_status") == expected_status,
        "ALGO-C14-STATUS",
        f"certificate_status={receipt.get('certificate_status')!r} contradicts expected {expected_status!r}",
    )
    return True


__all__ = [
    "SEMANTIC_C14_V3_SCHEMA",
    "VALID_PROVENANCE_CLASSES",
    "VALID_INTERPRETATION_TIERS",
    "build_algorithms_semantic_c14_v3_receipt",
    "verify_algorithms_semantic_c14_v3_receipt",
]
