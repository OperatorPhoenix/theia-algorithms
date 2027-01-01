"""Reproducible demonstration of all 10 `theia-algorithms` families (`-I -P -B -O`-safe)."""
from __future__ import annotations

import json

import theia_algorithms as ta


def main() -> int:
    res = ta.run_all_ten_family_demos()
    print(json.dumps(res, indent=2, sort_keys=True))
    return 0 if res["all_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
