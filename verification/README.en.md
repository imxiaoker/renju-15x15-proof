[中文](README.md) · [English](README.en.md)

# Independent verification of the 35-ply Renju bound from H8

16 December 2026

Replay of the 62 original proof volumes and verification of the published web strategy agree. After opening at H8, Black can answer every legal White move and complete an exact five by ply 35. **The latest finish for this particular strategy is ply 35.** A faster strategy could exist. Establishing optimality would also require ruling out every forced win by ply 33.

## Rules and scope

The players alternate placing one stone on an initially empty 15 × 15 board. Neither may swap colors or pass. The opening stone and the winning move both count. Black places at most 18 stones and White at most 17. White may play on any vacant point and wins with five or more in a row. An exact five wins immediately for Black, even if the same move also creates a forbidden pattern. Otherwise overlines, double-fours and double-threes are forbidden. An extension of a three may not simultaneously make five, and its legality is checked recursively.

The upstream search also restricts the region of play for Black and prescribes 18 Black moves. Removing constraints on Black leaves the strategy available. The second checker does not enforce those extra restrictions. Permitting passes or applying a [tournament opening procedure](https://www.renju.net/starting/) changes the available actions. See [sections 3, 5, 9 and 12 of the international rules](https://www.renju.net/rifrules/). A virtual pass in a local tactical test does not cover a real pass at every White turn.

## Evidence and chronology

- [Wágner and Virág (2001)](https://doi.org/10.3233/ICG-2001-24104) reported a first-player win in Renju. The 47-ply line discussed on [page 290 of the 2002 survey](https://web.mit.edu/6.034/wwwbob/GamesSolved.pdf#page=14) did not establish the minimum winning length.
- An indexed excerpt from a [Little Golem discussion](https://littlegolem.net/jsp/forum/topic2.jsp?forum=70&topic=193) attributes a 35-ply result for 15 × 15 Renju to SigmoidHzy on 21 October 2024. The old link now redirects to the home page, so the excerpt serves only as a historical lead. An [article by fiss-vinbows dated 31 July 2026](https://fiss-vinbows.jp/【連珠必勝定石】黒番が最短で勝てる手数は35手？/) gives 35-ply examples for the 花月 and 浦月 openings. One line alone cannot bound the length after every alternative defense.
- The [certificate commit by pphy96826-coder](https://github.com/pphy96826-coder/Renju/commit/67858f532157aecce3d9a94d12b5cdbd08fe48db) is dated 13 December 2026 at 02:31:52 Beijing time. The commit timestamp alone cannot establish when the repository first became public. Verification used [revision f19fe937](https://github.com/pphy96826-coder/Renju/tree/f19fe9375dfe5fbef5b61722b6fccf0f656913cc). See the [proof summary](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/proof/Summary-v80.md), [original replay program](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/proof/work/v77/fastverify78/replay.cpp), [opening table](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/proof/Openings-v80.csv) and [interactive strategy](https://pphy96826-coder.github.io/Renju/).

## Results

| Check | Result |
| --- | --- |
| Original certificates | `make test` and `make verify JOBS=4` passed. Integrity checks covered 198 files. The 62 volumes contain 12,335,744 decision records. Full verification took 126.203 seconds. |
| Opening coverage | The 224 possible White moves at ply two form 35 symmetry classes. After fixing Black's third ply, each has 222 replies at ply four. The 7,770 representative positions account for 49,728 actual combinations. |
| Main replay | The checker verified legal Black play, absence of an earlier White win and the worst-case move count in all volumes. `--sample` applies to a supplementary referee comparison and leaves full replay intact. |
| Second checker | The latest finishes were ply 35 for 18 classes, ply 33 for 13 and ply 31 for 4. Of the starts after ply four, 108 representatives can reach ply 35, corresponding to 664 actual combinations. |
| Terminal histories | Of 7,376,459,620,884 histories, 884,633,856 end at ply 35. Distinct move orders count separately. The counts do not give probabilities of occurrence in play. |
| Rules and runtime checks | All 9 directed tests passed. On 30,000 random boards, 10 candidate moves each gave 300,000 comparisons. Both referees agreed on the three outcomes of ordinary move, exact five and foul. Address and undefined behavior sanitizers and standard library assertions passed with leak detection disabled. |
| Mutated data | The checker rejected a missing White reply at ply four, a second stone on H8 at ply five and a false win at ply seven. Zeroing all 1,148,137 distance bytes left the result unchanged. |

The history counts and group statistics come from the C++ checks. The accompanying Lean theorems establish the winning bound and the existence of a strategy without assuming those counts.

## How the second checker covers White's moves

The second checker was written after examining the upstream project and uses the same strategy data. In standalone runs it calls none of the upstream referee, search or verification code. It checks Black's legality and the winning bound against each White reply. The web interface and bytewise equivalence of the two encodings are outside its scope.

1. Reconstruct the symmetry classes from the row and column offsets of White's second ply relative to the center. Check the size of each class. Black's third ply is fixed before White plays the fourth.
2. Count the consecutive Black stones through the new move in four directions and examine the first empty point on each side. Count different completions of the same set of stones once. Check the legality of extensions to a straight four recursively.
3. Handle listed White replies individually and send remaining vacant intersections to the default continuation. A set represents the possible locations of one unresolved White stone. If two sets arise, expand the smaller one and exclude collisions. Where the foul ruling is ambiguous, restore the unresolved stone at each possible location and check again. After every Black move, test whether White can win immediately.
4. At a proposed immediate win, recompute every legal Black winning point and check that the unresolved White stone and the current reply cannot block them all. Recurse on the remaining branches. The run made 80,437,524 grouped node visits and 464,023 additional pointwise foul checks.
5. At each Black move, take the latest finish over all White replies. The move establishes the bound only if every legal reply meets the deadline.

## Offline replay

In the standalone verification kit, run the command below from the directory containing `replay.py`. It requires Python 3.10 or later, GNU g++ with C++17 support and libstdc++. The recorded run used Ubuntu 26.04, GCC 15.2 and Python 3.14.4. Compilation takes place in a temporary directory. Replay needs no network access, playing engine or GPU.

```sh
python3 replay.py --controls
```

`read.py` unpacks the web strategy, `audit.cpp` checks it and `control.py` tests mutations on temporary copies. `logs/run.log` records the upstream replay and `logs/independent.log` the second checker's output. `logs/controls.log`, `logs/sanitized.log` and `logs/diff.log` record the mutation tests, sanitizer run and referee comparison respectively. The extra referee comparison requires compiling `diff.cpp` together with the upstream `proof/work/v77/fastverify78/replay.cpp`.

The offline kit omits the original 62 volumes. To replay them, check out the pinned upstream revision, run the following commands there and compare the first output with the commit below.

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

The strategy and game data are from H8 v80 by [pphy96826-coder / Renju](https://github.com/pphy96826-coder/Renju), under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The kit retains the original `strategy.h8`. Only the JSON configuration from the upstream page is included in `docs/index.html` for the verifier.
