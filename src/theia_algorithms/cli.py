"""Command-line interface for `theia-algorithms` (`v0.1.0`)."""
from __future__ import annotations

import argparse
import json
from typing import Sequence

from .demos import run_all_ten_family_demos
from .scoping import HARDWARE_CLAIM_LEVELS


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="theia-algorithms", description="THEIA Algorithms & Idealized Hardware CLI")
    sub = ap.add_subparsers(dest="cmd")
    sub.add_parser("self-check", help="Run all 10 certified families and verify every Semantic C14 v3 receipt")
    sub.add_parser("scoping", help="Print the 4-level hardware claim scoping contract")
    args = ap.parse_args(list(argv) if argv is not None else None)

    if args.cmd == "scoping":
        print(json.dumps({"hardware_claim_levels": list(HARDWARE_CLAIM_LEVELS)}, indent=2))
        return 0
    res = run_all_ten_family_demos()
    print(json.dumps(res, indent=2, sort_keys=True))
    return 0 if res["all_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
