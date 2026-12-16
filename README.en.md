[中文](README.md) · [English](README.en.md)

# A Lean 4 proof of a 35-ply win in Renju

[Peixu Yan](https://github.com/imxiaoker) · [v1.0.0](https://github.com/imxiaoker/renju-15x15-proof/releases/tag/v1.0.0) · [Citation](CITATION.cff)

**On an empty 15 × 15 board, Black can open at H8 and force a legal exact five by ply 35, with no swaps or passes.** A ply is one stone placed by either player. The bound includes the opening stone and the winning move, so Black plays at most 18 stones.

An exact five wins immediately for Black and takes precedence over any simultaneous foul. Otherwise an overline, a double-four or a double-three is forbidden. A three must have a legal extension to a straight four that does not itself win. Determining whether the extension is legal requires a recursive check. White can play on any vacant intersection and wins with five or more in a row. The theorem leaves the minimum winning length open and does not cover tournament opening procedures with swaps or prescribed moves.

| Document | Contents |
| --- | --- |
| [Strategy data and encoding](data/PROVENANCE.en.md) | Upstream version, attribution, record layout and edge-by-edge comparison |
| [Lean verification record](records/validation.en.md) | Per-book timings, axiom dependencies, kernel replay and tests |
| [Independent verification report](verification/README.en.md) | Replay of the 62 original volumes, a second C++ checker and terminal counts |

## Theorems

[Upper.lean](Upper.lean) gives three statements of the bound.

| Theorem | Statement |
| --- | --- |
| `upper35` | `Renju.BW 35 .black 0 0`. Black chooses a move, every legal White reply must be covered, and each move consumes one ply. |
| `renju35` | `Renju.Game.WinWithin 35 .black 0 0`, expressed in terms of board coordinates, contiguous lines and the recursive foul rule. |
| `strategy35` | One Black strategy depends only on the sets of occupied points of each color. Against every legal White strategy, even one using the full history, play ends in an exact five for Black on an odd ply at most 35. |

```lean
import Upper
open Renju.Game

example : WinWithin 35 .black 0 0 := renju35

example :
    ∃ σ : Policy, σ 0 0 = (7,7) ∧ ∀ τ : Reply, Permitted τ →
      ∃ t, t ≤ 35 ∧ t % 2 = 1 ∧ EndsInFive σ τ [] .black 0 0 t :=
  strategy35
```

A `Point` has type `Fin 15 × Fin 15`. Rows and columns are numbered from zero at the upper left corner, A15. H8 is `(7,7)`, with index 112. Two natural numbers encode the two sets of stones as bit masks. The empty board is `0 0`.

[The strategy proof](Upper/Strategy.lean) defines `EndsInFive` by the actual number of stones played and proves that a legal White strategy exists. Given both strategies, the history, the player to move and the position, `unique_length` makes the terminal ply unique. The existence proof uses classical choice to select a move attaining the least winning budget at each winnable position. The books supply concrete moves for replay.

## Reproduction

Install [Lean 4.36.0](lean-toolchain), Lake and Python 3.10 or later. Only the Lean toolchain and the Python standard library are required. With the toolchain installed, run the following command offline from a freshly extracted project root.

```sh
python tools/build.py -j 4
```

The driver checks the source files and data, builds 35 certificate modules in batches, builds `Upper`, and runs the dependency audit, kernel replay and regression tests. Batch logs and exit codes go to `build-logs/`. On a machine with limited memory, use `-j 1`. On Windows the scheduler also limits concurrency according to available commit capacity. The `--cases-only` option stops after the certificate modules.

Running the command again reuses the `.lake` cache. Start from a fresh extraction to recompute all certificates. The `book%` elaborator reads data at elaboration time. Changes to the books require updated checksums and case modules followed by a clean build. The [source manifest](records/proof.sha256) pins 57 proof and configuration files for this release.

For a completed build, the following commands check the individual results.

```sh
python tools/source_audit.py
python tools/audit_books.py
python tools/generate_cases.py --check
lake env lean tests/Use.lean
lake env lean Audit.lean
lake env leanchecker --fresh -v Upper
python tools/regress.py
```

## Coverage of White's replies

1. The [game model](Upper/Model.lean) quantifies over 225 intersections. The winning predicate is false at zero remaining plies. On White's turn it also requires a vacant point, which rules out a vacuous win on a full board.
2. The proofs for [lines](Upper/Geometry.lean), [exact fives](Upper/Exact.lean) and [fouls](Upper/FoulSpec.lean) connect the coordinate definitions to the bitwise referee. Threes and fours are identified by their sets of occupied Black points. Every hypothetical extension reduces the number of intersections without a Black stone, so the recursion terminates. `foul_iff` and `bw_iff` establish equivalence for the foul rule and the game respectively.
3. The [checker](Renju/Check.lean) reads a Black move at each node, handles listed White replies individually and sends the remaining vacant points to a default continuation. A set can represent the possible locations of one unresolved White stone. The [finishing lemmas](Upper/Finish.lean) guarantee that Black retains a winning point for every permitted placement of that stone and the current White reply.
4. The [soundness proof](Upper/Sound.lean) proceeds by induction on the number of rounds. `visit_sound` gives a budget of `2*n+1` plies, and `check_sound` establishes the remaining 33 plies after White's first move. The calculation does not rely on stored distances. The [cache equivalence proof](Cases/Backend.lean) shows that the accelerated and direct checkers return the same value. The build uses the direct checker for 9 books and the accelerated checker for 26.
5. The [opening reduction](Upper/Entry.lean) joins Black's first move, White's reply and the subsequent strategies. The kernel evaluates `fullBoard` in [Upper.lean](Upper.lean) to check all 224 possible White replies at ply two. Each orientation of a book is checked on the actual board, so the proof needs no assumption that symmetries preserve the foul rule. With Black's third ply fixed in each case, the books cover 224 × 222 = 49,728 combinations of White's moves at plies two and four.

## Proof dependencies

[Audit.lean](Audit.lean) checks the dependencies of the compiled theorems, the types of the native computations and their entry points. It compares all 34,133,897 embedded bytes against the books on disk. The general proofs and opening coverage use a subset of Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`. Each of the three final theorems also depends on the same 35 `native_decide` results. These require trust in the Lean compiler and native runtime.

`leanchecker --fresh` replays declarations in an empty environment and accepts native results as axioms. Recomputing those results requires a fresh build from the sources and books. The Python converters, logs and checksums are outside the logical premises.

## Attribution and related work

The strategy comes from [H8 v80 by pphy96826-coder](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/README.md#L7-L9), which already gives a computer-verified 35-ply bound under these rules. This project re-encodes the published web strategy and formalizes the rules, checker soundness and strategy theorem. The strategy data are distributed under [CC BY 4.0](data/CC-BY-4.0.txt). The upstream search region and 18 prescribed Black moves are not hypotheses of the theorem.

[Wágner and Virág (2001)](https://doi.org/10.3233/ICG-2001-24104) reported a first-player win in Renju. The author's earlier [freestyle Gomoku archive, v2.1](https://zenodo.org/records/25181359), contains the certificates, checkers and Lean formalization accompanying the 33-ply bound for 15 × 15 freestyle Gomoku. Freestyle rules allow Black to win by overline and impose no forbidden moves. This project proves the bound for Renju with its exact-five and forbidden-move rules.

As of 16 December 2026, a search of public records on GitHub, Zenodo, arXiv, OpenAlex, Crossref and DataCite found no earlier Lean formalization of the 35-ply Renju bound under the rules above. Unpublished and unindexed work falls outside this search. Local file and build timestamps document verification and do not establish a public release date.

Search terms included `Renju`, `restricted Gomoku`, `35 plies`, `forbidden moves`, `Lean` and `formal verification`, with cross-checks using 连珠, 五子棋 and 禁手. An OpenAlex title and abstract search for `renju` returned 53 records. A Zenodo keyword search for `renju` returned 34. Both counts include unrelated uses of the term. The [formalization of seven-in-a-row](https://github.com/huaxiin/huaxin_math_lab) concerns a different board and different winning conditions.
