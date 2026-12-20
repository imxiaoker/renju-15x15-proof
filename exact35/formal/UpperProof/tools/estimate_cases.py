"""Approximate Lean visit counts, not a validation or wall-clock benchmark.

Every explicit continuation is counted once. A default edge from a node
already carrying a White domain branches once per element of that domain.
The estimate ignores single-point exclusions of a variable stone on later
explicit replies. It treats each listed exception as a playable point.
"""
from __future__ import annotations

import argparse
import csv
from functools import cache
from pathlib import Path
import struct

DATA = Path(__file__).resolve().parents[1] / "data"
WORD = struct.Struct("<I").unpack_from


def predict(buf: bytes) -> int:
    @cache
    def cost(p: int, ply: int) -> tuple[int, int, int]:
        # Unresolved-domain cost is modelled as a + c * len(X).
        # first holds the estimate with no unresolved White stone.
        first, a, c = 1, 1, 0
        n = buf[p+1]
        for at in range(p+5, p+5+4*n, 4):
            child = WORD(buf, at)[0] >> 8
            f0, a0, c0 = cost(child, ply+2)
            first += f0
            a += a0
            c += c0
        default = WORD(buf, p+1)[0] >> 8
        if default:
            _, a0, c0 = cost(default, ply+2)
            child_cost = a0 + c0 * (225 - ply - n)
            first += child_cost
            c += child_cost
        return first, a, c

    answer = cost(1, 3)[0]
    cost.cache_clear()
    return answer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--a15-seconds", type=float,
                        help="compute time in seconds for all 4 orientations of A15")
    opt = parser.parse_args()
    with (DATA / "index.csv").open(encoding="utf-8") as f:
        rows = list(csv.DictReader(f))
    counts = {}
    for row in rows:
        n = predict((DATA / row["file"]).read_bytes())
        m = int(row["orbit_size"])
        counts[row["white2"]] = (n, m, n*m)
    base = counts["A15"][2]
    print("class,visits_per_orientation,orientations,visits_all,relative_to_A15")
    for label, (n, m, total) in sorted(counts.items(), key=lambda t: -t[1][2]):
        print(f"{label},{n},{m},{total},{total/base:.5f}")
    one = sum(c[0] for c in counts.values())
    all_visits = sum(c[2] for c in counts.values())
    print(f"total,{one},224,{all_visits},{all_visits/base:.5f}")
    if opt.a15_seconds is not None:
        print(f"Single-worker seconds, excluding compilation: {opt.a15_seconds*all_visits/base:.2f}")


if __name__ == "__main__":
    main()
