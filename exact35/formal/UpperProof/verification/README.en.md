[中文](README.md) [English](README.en.md)

# Independent verification of the 35-ply Renju bound from H8

16 December 2026

**After H8, this strategy forces an exact five against every legal White defense. The latest win occurs on ply 35.** Replay of the 62 original certificate volumes and an independent check of the web strategy agree.

## Rules

Players alternate placing stones on an empty 15 × 15 board, with no swaps or passes. Each stone counts as one ply. White may play on any vacant point and wins with five or more in a row. An exact five wins immediately for Black. Otherwise an overline, double-four or double-three is forbidden. A three must have a legal extension to a straight four that does not itself make five. The same rules apply recursively to that extension. See the [international rules](https://www.renju.net/rifrules/).

The upstream search limits where Black can play and prescribes 18 Black moves. The independent checker verifies the same strategy under the rules above without those search restrictions.

## Materials

The strategy and data come from [H8 v80 by pphy96826-coder](https://github.com/pphy96826-coder/Renju/tree/f19fe9375dfe5fbef5b61722b6fccf0f656913cc) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The final table identifies the revision and file digests.

[Proof summary](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/proof/Summary-v80.md) [Original replay program](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/proof/work/v77/fastverify78/replay.cpp) [Opening table](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/proof/Openings-v80.csv) [Interactive strategy](https://pphy96826-coder.github.io/Renju/)

## Results

| Check | Result |
| --- | --- |
| Original certificates | `make test` and `make verify JOBS=4` passed. Integrity checks covered 198 files. The 62 volumes contain 12,335,744 decision records. Full verification took 126.203 seconds. |
| Opening coverage | The 224 possible White moves at ply two form 35 symmetry classes. For each representative, the strategy fixes Black’s move at ply three, leaving 222 replies at ply four. The 7,770 representative positions account for 49,728 actual combinations. |
| Main replay | The replay checks every volume for legal Black moves, possible earlier White wins and the latest finish. Only the supplementary referee comparison uses `--sample`. |
| Independent checker | The latest finish was ply 35 for 18 classes, ply 33 for 13 and ply 31 for 4. Of the positions after White 4, 108 representatives can reach ply 35, corresponding to 664 actual combinations. |
| Terminal histories | Of 7,376,459,620,884 histories, 884,633,856 end at ply 35. Distinct move orders count separately. |
| Rules and runtime checks | All 9 directed tests passed. On 30,000 random boards, 10 candidate moves each gave 300,000 comparisons. Both referees agreed on the three outcomes of ordinary move, exact five and foul. Address and undefined behavior sanitizers and standard library assertions passed with leak detection disabled. |
| Mutated data | The checker rejected a missing White reply at ply four, a second stone on H8 at ply five and a false win at ply seven. Zeroing all 1,148,137 distance bytes left the result unchanged. |

The C++ replay counts the move sequences and groups the positions. The accompanying Lean theorems establish the winning bound and the existence of a strategy.

## How the independent checker covers White’s replies

The independent checker was implemented separately after reviewing the upstream project. It reads the same strategy data, applies its own referee and checks the winning bound against every legal White reply.

1. Reconstruct the symmetry classes from the row and column offsets of White’s first stone relative to the center. Check the size of each class and fix Black’s move at ply three before considering White’s replies at ply four.
2. Count the consecutive Black stones through the new move in four directions and examine the first empty point on each side. Count different completions of the same set of stones once. Check the legality of extensions to a straight four recursively.
3. Handle listed White replies individually and send remaining vacant intersections to the default continuation. A set represents the possible locations of one unresolved White stone. If two sets arise, expand the smaller one and exclude collisions. Where the foul ruling is ambiguous, restore the unresolved stone at each possible location and check again. After every Black move, test whether White can win immediately.
4. At a proposed immediate win, recompute every legal Black winning point and check that the unresolved White stone and the current reply cannot block them all. Recurse on the remaining branches. The run made 80,437,524 grouped node visits and 464,023 additional pointwise foul checks.
5. On return from each branch, compare the latest finish over all legal White replies with the move budget at that node.

## Offline replay

The kit includes the original `strategy.h8` and retains only the JSON configuration from the web page in `docs/index.html`. Run the command below from the directory containing `replay.py` with Python 3.10 or later, GNU g++ with C++17 support and libstdc++. Compilation takes place in a temporary directory. The recorded run used Ubuntu 26.04, GCC 15.2 and Python 3.14.4.

```sh
python3 replay.py --controls
```

`read.py` unpacks the strategy, `audit.cpp` checks the moves and `control.py` tests mutations on temporary copies. `logs/run.log` and `logs/independent.log` record the upstream replay and independent check. `logs/controls.log`, `logs/sanitized.log` and `logs/diff.log` cover mutation tests, runtime checks and referee comparison respectively. To repeat the referee comparison, compile `diff.cpp` with the upstream `proof/work/v77/fastverify78/replay.cpp`.

## Replaying the 62 original volumes

Check out the upstream revision listed below. Compare the output of `git rev-parse HEAD` with the commit in the table before running the two `make` commands.

```sh
git rev-parse HEAD
make test
make verify JOBS=4
```

| Item | Identifier |
| --- | --- |
| Git commit | `f19fe9375dfe5fbef5b61722b6fccf0f656913cc` |
| SHA-256 of `proof/SHA256SUMS` | `8f734558bdb2cebc76e171ddf235af97939bad95527aa3b001a195b0719f615a` |
| SHA-256 of `docs/strategy.h8` | `3a0a52e8db9bac70dc1073d5ccc5c5bb8696743edba8b2802e1f8ed25aa709b7` |
