"""Check stored books and (optionally) compare each edge against upstream data.

This is a provenance check only. All game claims are checked separately in Lean.
"""
from __future__ import annotations

import argparse
import csv
import gzip
import hashlib
import json
import re
import struct
from array import array
from pathlib import Path

FRESH = 0xffffffff

DATA = Path(__file__).resolve().parents[1] / "data"
U32 = struct.Struct("<I").unpack_from


def require(ok: bool, problem: str) -> None:
    if not ok:
        raise ValueError(problem)


def upstream(path: Path):
    root = path / "docs"
    raw = gzip.decompress((root / "strategy.h8").read_bytes())
    m = re.search(rb'<script type="application/json" id="config">(.*?)</script>',
                  (root / "index.html").read_bytes(), re.S)
    if m is None:
        raise ValueError("no upstream configuration")
    config = json.loads(m[1])
    require(hashlib.sha256(raw).hexdigest() == config["digest"] ==
            "21f0c8b18f43e6bc501d577aded789bfed6b76fa2b10842db0ae056f8e1b6081", "source digest")
    start = array("I")
    i = 0
    while i < len(raw):
        start.append(i)
        i += 7 + 5*raw[i+2]
    require(i == len(raw) and len(start) == 1_148_137, "source geometry")
    return raw, config["first"], start


def book(buf: bytes, row: dict, origin, all_ids: bytearray):
    # Separate record boundary pass. Non-root edges must point strictly back.
    w, b = int(row["white2_index"]), int(row["black3_index"])
    require(buf[0] == 0 and buf[1] == b and buf[2] == 222 and not any(buf[3:6]), "opening header")
    require(len(set((w, b, 112))) == 3 and 0 <= w < 225 and 0 <= b < 225, "opening moves")
    # State 0 means not a record, FRESH is an unseen record, any other
    # number is the upstream ID already paired with this byte address.
    mapping = array('I', [0]) * len(buf)
    count = 1
    p = 894
    while p < len(buf):
        require(buf[p] < 225 and p+5 <= len(buf), "invalid black point")
        n = buf[p+1]
        p2 = p+5+4*n
        require(p2 <= len(buf), "truncated record")
        d = U32(buf, p+1)[0] >> 8
        require(d == 0 or (d < p and mapping[d]), "invalid fallback address")
        last = -1
        for addr in range(p+5, p2, 4):
            v = U32(buf, addr)[0]
            x = v & 255
            require(last < x < 225 and 0 < v >> 8 < p and mapping[v >> 8], "exception order/address")
            last = x
        mapping[p] = FRESH
        count += 1
        p = p2
    require(p == len(buf) and count == int(row["records_including_black3"]), "incorrect record count")

    # Forward traversal. With an upstream checkout, match fields and pointers
    # directly, without assuming the same numerical labels or record order.
    q = []
    missing = set(range(225)) - {112, b, w}
    for addr in range(6, 894, 4):
        x, k = buf[addr], U32(buf, addr)[0] >> 8
        require(0 < k < len(mapping) and mapping[k] and x in missing, "invalid White 4")
        missing.remove(x)
        q.append((k, origin[1][str(w)][x] if origin else k))
    require(not missing, "missing White 4")
    visited = 1
    seen_ids = bytearray(len(all_ids))
    while q:
        p, src = q.pop()
        if mapping[p] != FRESH:
            require(mapping[p] == src, "conflicting upstream IDs")
            continue
        require(0 < src < FRESH, "invalid source ID")
        if origin:
            require(not seen_ids[src], "duplicate upstream ID")
            seen_ids[src] = 1
            all_ids[src] = 1
        mapping[p] = src
        visited += 1
        n = buf[p+1]
        default = U32(buf, p+1)[0] >> 8
        if origin:
            raw, _, start = origin
            orig = start[src]
            require(buf[p] == raw[orig] and n == raw[orig+2], "different move or exception count")
            q.append((default, U32(raw, orig+3)[0]))
        else:
            q.append((default, default))
        for j in range(n):
            a = p+5+4*j
            child = U32(buf, a)[0] >> 8
            if origin:
                off = orig+7+5*j
                require(buf[a] == raw[off], "different White reply")
                q.append((child, U32(raw, off+1)[0]))
            else:
                q.append((child, child))
    require(visited == count, "unreachable records")
    return count


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--source", type=Path, help="upstream checkout for full field comparison")
    args = cli.parse_args()
    hashes = {}
    for line in (DATA / "SHA256SUMS").read_text().splitlines():
        expected, fn = line.split("  ")
        require(Path(fn).name == fn and fn not in hashes, "bad manifest")
        hashes[fn] = expected
        require(hashlib.sha256((DATA / fn).read_bytes()).hexdigest() == expected, fn + " checksum")
    with (DATA / "index.csv").open(encoding="utf-8") as inp:
        rows = list(csv.DictReader(inp))
    require(len(rows) == 35 and len(hashes) == 37 and
            set(hashes) == {"CC-BY-4.0.txt", "index.csv"} | {row["file"] for row in rows},
            "unexpected inventory")
    origin = upstream(args.source) if args.source else None
    total = count = 0
    used = bytearray(len(origin[2]) if origin else 0)
    for row in rows:
        f = row["file"]
        buf = (DATA / f).read_bytes()
        require(hashes[f] == row["sha256"] and len(buf) == int(row["bytes"]), f + " metadata")
        count += book(buf, row, origin, used)
        total += len(buf)
    print(f"PASS {len(rows)} books, {total} bytes, {count} records including 35 roots")
    if origin:
        print(f"PASS edge comparison, {sum(used)} distinct nonzero upstream IDs")


if __name__ == "__main__":
    main()
