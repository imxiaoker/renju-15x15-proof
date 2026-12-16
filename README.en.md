[中文](README.md) [English](README.en.md)

# A Lean 4 proof of a 35-ply win in Renju

[Peixu Yan](https://github.com/imxiaoker) [Release v1.1.0](https://github.com/imxiaoker/renju-15x15-proof/releases/tag/v1.1.0) [Citation](CITATION.cff)

AI agents participated in writing the code for this Lean formalization.

**On an empty 15 × 15 board, Black opens at H8. With no swaps or passes, one Black strategy forces an exact five by ply 35 against every legal White defense.** Each stone counts as one ply, so Black plays at most 18 stones. Whether 35 is optimal remains open.

An exact five wins immediately for Black. Otherwise an overline, double-four or double-three is forbidden. A three must have a legal extension to a straight four that does not itself make five. The same rules apply recursively to that extension. White may play on any vacant point and wins with five or more in a row.

| Document | Contents |
| --- | --- |
| [Strategy data and encoding](data/PROVENANCE.en.md) | Upstream version, attribution, record layout and edge-by-edge comparison |
| [Lean verification record](records/validation.en.md) | Per-book timings, axiom dependencies, kernel replay and tests |
| [Independent verification report](verification/README.en.md) | Replay of the 62 original volumes, a second C++ checker and terminal counts |

## Theorems

[Upper.lean](Upper.lean) gives three statements of the bound.

| Theorem | Statement |
| --- | --- |
| `upper35` | `Renju.BW 35 .black 0 0`. Black chooses a move and must cover every legal White reply. Each move consumes one ply. |
| `renju35` | `Renju.Game.WinWithin 35 .black 0 0`, expressed in terms of board coordinates, contiguous lines and the recursive foul rule. |
| `strategy35` | One Black strategy depends only on the current board. Against any legal White strategy, even one using the entire history, Black wins with an exact five on an odd ply no later than ply 35. |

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

The [strategy proof](Upper/Strategy.lean) defines `EndsInFive` by the number of stones played and proves that a legal White strategy exists. For fixed strategies, history, side to move and position, `unique_length` gives a unique terminal ply. The proof uses classical choice to select a move with the smallest winning bound at each winnable position. The books supply concrete moves for replay.

## Reproduction

Install [Lean 4.36.0](lean-toolchain) with Lake and Python 3.10 or later. Run the following command from a freshly extracted project directory. The build runs offline and the Python scripts use only the standard library.

```sh
python tools/build.py -j 4
```

The script checks the source files and books, builds the 35 certificate modules in batches, then builds `Upper` and runs the dependency audit, kernel replay and regression tests. Logs and exit codes go to `build-logs/`. Use `-j 1` if memory is limited. On Windows the script also limits concurrency based on available commit memory. Use `--cases-only` to stop after the certificate modules.

Subsequent runs reuse the `.lake` cache. Because `book%` reads the books at compile time, changes to a book require updated digests, regenerated case modules and a clean build.

<details>
<summary>Individual checks after a full build</summary>

```sh
python tools/source_audit.py
python tools/audit_books.py
python tools/generate_cases.py --check
lake env lean tests/Use.lean
lake env lean Audit.lean
lake env leanchecker --fresh -v Upper
python tools/regress.py
```

</details>

## Coverage of White's replies

1. The [game model](Upper/Model.lean) covers all 225 intersections. The winning predicate is false at zero remaining plies. On White’s turn it also requires a vacant point.
2. The proofs for [lines](Upper/Geometry.lean), [exact fives](Upper/Exact.lean) and [fouls](Upper/FoulSpec.lean) connect the coordinate definitions to the bitwise referee. Threes and fours are identified by their sets of occupied Black points. Every hypothetical extension reduces the number of intersections without a Black stone, so the recursion terminates. `foul_iff` and `bw_iff` establish equivalence for the foul rule and the game respectively.
3. The [checker](Renju/Check.lean) reads a Black move at each node, handles listed White replies individually and sends the remaining vacant points to a default continuation. A set can represent the possible locations of one unresolved White stone. The [finishing lemmas](Upper/Finish.lean) guarantee that Black retains a winning point for every permitted placement of that stone and the current White reply.
4. The [soundness proof](Upper/Sound.lean) proceeds by induction on rounds. `visit_sound` gives a bound of `2*n+1` plies, and `check_sound` allows 33 plies after White’s first move. The checker tracks the remaining rounds along each branch. The [cache equivalence proof](Cases/Backend.lean) shows that the direct and accelerated checkers agree. The build uses the direct checker for 9 books and the accelerated checker for 26.
5. The [opening reduction](Upper/Entry.lean) joins the first two moves to the subsequent strategies. The Lean kernel evaluates `fullBoard` in [Upper.lean](Upper.lean) to verify coverage of all 224 White replies at ply two. The checker verifies each orientation of the 35 books on the actual board. For each reply, the strategy specifies Black’s move at ply three. White then has 222 choices at ply four, giving 224 × 222 = 49,728 pairs.

## Proof dependencies

In addition to Lean’s standard axioms, all three theorems depend on the same 35 `native_decide` results. These computations require trust in the Lean compiler and native runtime. `leanchecker --fresh` accepts the results as axioms during replay. A clean build recomputes them. The [verification record](records/validation.en.md) lists the axioms and links to the output of the [audit](Audit.lean).

## Attribution and related work

[H8 v80 by pphy96826-coder](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/README.md#L7-L9) gives a computational 35-ply bound under the same rules. This project re-encodes the web strategy, formalizes the rules in Lean and proves that the certificate checker is sound and a winning Black strategy exists. The strategy data are licensed under [CC BY 4.0](data/CC-BY-4.0.txt).

[Wágner and Virág (2001)](https://doi.org/10.3233/ICG-2001-24104) reported a first-player win in Renju. The author’s earlier [Lean formalization of 15 × 15 freestyle Gomoku](https://zenodo.org/records/25181359) gives a 33-ply bound under rules that allow Black to win by overline and impose no forbidden moves.
