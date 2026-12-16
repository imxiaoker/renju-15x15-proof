"""Emit deterministic umpire tests. Requires Python 3.10+, no dependencies.

The reference here grows contiguous runs, unlike the Lean window procedure.
Only --reference explicitly imports a second, separately supplied referee.
Run from the project directory, then run tests/Rules.lean on the result.
"""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import random

NORMAL, WIN, LONG, FOUR_FOUR, THREE_THREE = range(5)
PITCH = 21
PAD = [PITCH*(i//15 + 3) + i%15 + 3 for i in range(225)]
BOARD = set(PAD)


def umpire(black, white, point):
    occupied = black | {point}
    holes = BOARD - occupied - white
    four = set()
    extensions = defaultdict(list)
    over = False
    for step in (1, PITCH, PITCH-1, PITCH+1):
        run = {point}
        ends = {}
        for direction in (-step, step):
            gap = point + direction
            while gap in occupied:
                run.add(gap)
                gap += direction
            ends[direction] = gap
        if len(run) == 5:
            return WIN
        if len(run) > 5:
            over = True
            continue
        for direction, gap in ends.items():
            if gap not in holes:
                continue
            extra = gap + direction
            pattern = run.copy()
            while extra in occupied:
                pattern.add(extra)
                extra += direction
            if len(pattern) == 4:
                four.add(frozenset(pattern))
            other = ends[-direction]
            if (len(pattern) == 3 and other in holes and extra in holes
                    and other-direction not in occupied and extra+direction not in occupied):
                extensions[frozenset(pattern)].append(gap)
    if over:
        return LONG
    if len(four) >= 2:
        return FOUR_FOUR
    if len(extensions) >= 2:
        live = sum(any(umpire(occupied, white, gap) == NORMAL for gap in choices)
                   for choices in extensions.values())
        if live >= 2:
            return THREE_THREE
    return NORMAL


def mask(xs):
    return sum(1 << i for i in xs)


def index(square):
    return ord(square[0])-65+15*(15-int(square[1:]))


def generate(stream, external):
    counts = Counter()
    rng = random.Random(9813923)

    def test(stones, whites, b=112, xs=(), expected=None):
        B, W, X = map(mask, (stones, whites, xs))
        assert not B & W and not (B|W) >> b & 1 and not (B|W|(1<<b)) & X
        base = {PAD[p] for p in stones}
        fixed = {PAD[p] for p in whites}

        def judge(x=None):
            val = umpire(base, fixed if x is None else fixed | {PAD[x]}, PAD[b])
            if external is not None:
                cmp = external.judge(B, W if x is None else W | (1<<x), b)[0]
                if val != cmp:
                    raise ValueError(("different reference judgments", val, cmp, B, W, x, b))
            return val

        result = judge()
        if expected is not None and result != expected:
            raise ValueError(("failed directed case", expected, result))
        counts[result] += 1
        verdicts = [judge(x) for x in xs] if xs else [result]
        print(B | (1<<b), W, X, b, int(result > WIN), int(max(verdicts) <= WIN), file=stream)

    for B, W, result in [
        ("G8 I8 H7 H9", "", THREE_THREE),
        ("F8 G8 J8 D8", "", FOUR_FOUR),
        ("E8 F8 G8 I8 J8 H9 H10 H11 H12", "", WIN),
        ("F8 G8", "", NORMAL),
        ("G8 I8 H7 H9 F6 F7 F9", "K8", NORMAL),
        ("G8 I8 H7 H9 F6 F7", "K8", THREE_THREE),
    ]:
        test(list(map(index, B.split())), list(map(index, W.split())), expected=result)
    # Adding one White stone changes whether Black's extension is forbidden.
    for W, result in [("A1 C3 E2 F4 O15 J5", NORMAL), ("A1 C3 E2 F4 O15 J5 J10", THREE_THREE)]:
        test(list(map(index, "H8 K8 I7 I10 J6 J7 J9".split())),
             list(map(index, W.split())), index("I8"), expected=result)
    cells = list(range(225))
    small = [i for i in range(225) if max(abs(i%15-7),abs(i//15-7)) <= 5]
    for pool, extra in [(cells,2), (small,3)]:
        for _ in range(8000):
            rng.shuffle(pool)
            b = pool[0]
            j = rng.randrange(1, len(pool)-extra)
            k = rng.randrange(1, j+1)
            test(pool[1:k], pool[k:j], b, pool[j:j+extra])
    print("Normal, win, overline, double-four, double-three:", [counts[i] for i in range(5)])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path("build-logs/rules.txt"))
    parser.add_argument("--reference", type=Path, help="optional path to the original public reference.py")
    args = parser.parse_args()
    ext = None
    if args.reference:
        import importlib.util
        spec = importlib.util.spec_from_file_location("renju_reference", args.reference)
        ext = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(ext)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("x", encoding="ascii", newline="\n") as out:
        generate(out, ext)
