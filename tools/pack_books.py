"""Repack Renju H8 v80 as 35 independent inputs to a Lean checker.

Standard library only. Pass the local upstream checkout (see data/PROVENANCE.md).
No upstream scripts are run. No precomputed distance is included in the output.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import re
import struct
from array import array
from pathlib import Path

REV = "f19fe9375dfe5fbef5b61722b6fccf0f656913cc"
ORIGIN = "https://github.com/pphy96826-coder/Renju"
PACKED_SHA = "3a0a52e8db9bac70dc1073d5ccc5c5bb8696743edba8b2802e1f8ed25aa709b7"
RAW_SHA = "21f0c8b18f43e6bc501d577aded789bfed6b76fa2b10842db0ae056f8e1b6081"
INDEX_SHA = "0e2b0735f3e105faad7864e5977238630791d373d7a0bf861f3267c3d1c550bd"
CC_SHA = "9ba9550ad48438d0836ddab3da480b3b69ffa0aac7b7878b5a0039e7ab429411"
N = 225
CENTER = 112
NODE = struct.Struct("<BxBI")
EDGE = struct.Struct("<BI")
ZONE = {15*r+c for r in range(8) for c in range(r, 8)} - {CENTER}


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def require(ok: bool, detail: str) -> None:
    if not ok:
        raise ValueError(detail)


def pinned(path: Path, expected: str, *, text: bool = False) -> bytes:
    data = path.read_bytes()
    if text and digest(data) != expected:
        data = data.replace(b"\r\n", b"\n")
    require(digest(data) == expected, f"wrong upstream file: {path}")
    return data


def coord(x: int) -> str:
    return chr(65 + x % 15) + str(15 - x // 15)


def read_inputs(source: Path):
    doc = pinned(source / "docs/index.html", INDEX_SHA, text=True)
    meta = re.search(rb'<script type="application/json" id="config">(.*?)</script>', doc, re.S)
    if meta is None:
        raise ValueError("missing entry table")
    info = json.loads(meta[1])
    roots = {int(k): v for k, v in info["first"].items()}
    require(set(roots) == ZONE and len(roots) == 35, "white 2 representatives")
    packed = pinned(source / "docs/strategy.h8", PACKED_SHA)
    raw = gzip.decompress(packed)
    require(digest(raw) == RAW_SHA == info["digest"], "DAG content")
    require(len(raw) == info["size"] == 26_080_359, "DAG size")
    starts = array("I")
    i = 0
    while i < len(raw):
        move, n, fallback = NODE.unpack_from(raw, i)
        node = len(starts)
        if node == 0:
            require((move, n, fallback) == (255, 0, 0), "sentinel")
        else:
            require(move < N and fallback < node, "move or fallback")
        prev = -1
        for j in range(i + 7, i + 7 + n * 5, 5):
            square, child = EDGE.unpack_from(raw, j)
            require(prev < square < N and 0 < child < node, "exception")
            prev = square
        starts.append(i)
        i += 7 + n * 5
    require(i == len(raw) and len(starts) == info["count"] == 1_148_137, "record count")
    return roots, raw, starts


def repack(w: int, routes: list[int], raw: bytes, starts: array):
    require(len(routes) == N, "bad opening table")
    require(all(type(x) is int and 0 <= x < len(starts) for x in routes), "opening pointer")
    blocked = {x for x, child in enumerate(routes) if child == 0}
    require(len(blocked) == 3 and {w, CENTER} <= blocked, "occupied squares")
    b, = blocked - {w, CENTER}

    # Find every reachable record without copying shared subgraphs more than once.
    seen = set()
    todo = list(routes)
    while todo:
        node = todo.pop()
        if not node or node in seen:
            continue
        seen.add(node)
        i = starts[node]
        _, n, fallback = NODE.unpack_from(raw, i)
        if fallback:
            todo.append(fallback)
        for j in range(i + 7, i + 7 + 5 * n, 5):
            todo.append(EDGE.unpack_from(raw, j)[1])

    # Byte 0 is padding. The Black 3 root at byte 1 has a five-byte header,
    # then one (cell, child address) pair per actual White 4.
    buf = bytearray(1 + 5 + 222 * 4)
    addr = {0: 0}
    for node in sorted(seen):
        i = starts[node]
        move, n, fallback = NODE.unpack_from(raw, i)
        addr[node] = len(buf)
        buf.extend((move, n))
        buf.extend(addr[fallback].to_bytes(3, "little"))
        for j in range(i + 7, i + 7 + 5 * n, 5):
            square, child = EDGE.unpack_from(raw, j)
            buf.append(square)
            buf.extend(addr[child].to_bytes(3, "little"))
    require(len(buf) < 2**24, "book too large")
    buf[1:3] = bytes((b, 222))
    pos = 6
    for x, child in enumerate(routes):
        if child:
            buf[pos] = x
            buf[pos+1:pos+4] = addr[child].to_bytes(3, "little")
            pos += 4
    require(pos == 894, "opening coverage")
    return b, seen, bytes(buf)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help=f"local {ORIGIN} checkout at {REV}")
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parents[1] / "data")
    parser.add_argument("--check", action="store_true", help="byte-compare the existing files without writing")
    opt = parser.parse_args()
    roots, raw, starts = read_inputs(opt.source)
    if not opt.check:
        opt.output.mkdir(exist_ok=True, parents=True)
    sums = {}

    def emit(name: str, data: bytes) -> None:
        path = opt.output / name
        if opt.check:
            require(path.read_bytes() == data, f"book differs: {name}")
        elif not path.is_file() or path.read_bytes() != data:
            path.write_bytes(data)
        sums[name] = digest(data)

    rows = ["file,white2,white2_index,black3,black3_index,orbit_size,white4,records_including_black3,bytes,sha256\n"]
    used = set()
    copies = 0
    total = 0
    for w in sorted(roots):
        b, seen, data = repack(w, roots[w], raw, starts)
        file = coord(w) + ".bin"
        emit(file, data)
        count = 4 if w % 15 in (7, w // 15) else 8
        rows.append(f"{file},{coord(w)},{w},{coord(b)},{b},{count},222,{len(seen)+1},{len(data)},{sums[file]}\n")
        used.update(seen)
        copies += count
        total += len(data)
        print(file, "Black 3", coord(b), len(seen) + 1, "records", len(data), "bytes", flush=True)
    require(copies == 224, "orbit sizes")
    emit("index.csv", "".join(rows).encode())
    emit("CC-BY-4.0.txt", pinned(opt.source / "LICENSES/CC-BY-4.0.txt", CC_SHA, text=True))
    emit("SHA256SUMS", "".join(f"{v}  {k}\n" for k, v in sorted(sums.items())).encode())
    print("PASS", len(roots), "books,", total, "bytes,", len(used), "distinct nonzero upstream record IDs")
    print("SHA256SUMS", sums["SHA256SUMS"])


if __name__ == "__main__":
    main()
