[中文](README.md)　[Full proof](exact35/README.en.md)　[Verification record](exact35/RESULTS.en.md)　[Reproduction](exact35/REPRODUCE.en.md)　[Citation](CITATION.cff)

# The shortest forced win in 15×15 Renju with Black opening at H8

Black needs exactly 35 plies to force a win. Each stone counts as one ply, so ply 35 is Black's 18th move.

A single Black strategy, based on the current position alone, forces an exact five by ply 35 against every legal defense. White can reply at H9 and keep Black from winning through ply 34. When those two strategies meet, Black wins on ply 35.

The [main theorem](exact35/formal/Exact.lean), `Renju.Lower.sharp35`, holds for every natural number d.

```lean
Guaranteed d ↔ 35 ≤ d
```

Here `Guaranteed d` means that Black can choose one strategy that wins within d plies against every legal White strategy.

Download the full project with [English comments](https://github.com/imxiaoker/renju-15x15-proof/releases/download/v2.0.1/renju-15x15-proof-v2.0.1.zip) or [Chinese comments](https://github.com/imxiaoker/renju-15x15-proof/releases/download/v2.0.1/renju-15x15-proof-v2.0.1-zh.zip). The proof code and data are identical. See [v2.0.1](https://github.com/imxiaoker/renju-15x15-proof/releases/tag/v2.0.1) for the checksums.

## White's reply at H9

Black moves 16 times from ply 3 through ply 33. If White can defend against all 16 moves, Black cannot force a win by ply 34, since White plays next.

The [opening theorem](exact35/formal/AfterH9.lean) gives the exact length after H9, G8, I8 or H7. From Black's turn at ply 3, the shortest forced win takes 33 more plies. The first two stones are already on the board.

## Rules

After H8 the players alternate on empty points, with no swaps, passes or further opening restrictions. An exact five wins immediately for Black. Otherwise an overline, a double four or a double three is forbidden. A three must have an extension to a straight four that neither makes five nor commits a foul. The same test applies recursively to the extension. White wins with five or more in a row.

See the [coordinate model](exact35/formal/UpperProof/Upper/Model.lean), [bitboard model](exact35/formal/UpperProof/Upper/Spec.lean) and [foul rule](exact35/formal/UpperProof/Upper/FoulSpec.lean).

## Proof

| Claim | Lean source |
|---|---|
| Black wins by ply 35 against all 224 first replies | [Upper.lean](exact35/formal/UpperProof/Upper.lean) |
| After H9, White can defend for 16 Black turns | [Solutions.lean](exact35/formal/Proofs/Solutions.lean) |
| One White strategy works against every Black positional strategy | [FixedH9.lean](exact35/formal/Lower/FixedH9.lean) |
| The shortest forced win and the outcome when the two strategies meet | [Exact.lean](exact35/formal/Exact.lean) |

The [verification record](exact35/RESULTS.en.md) gives the coverage counts, axiom dependencies and data sources. The [reproduction instructions](exact35/REPRODUCE.en.md) describe how to rebuild the proof from the 258 volumes. The theorem uses `native_decide` and requires trust in the Lean compiler and native runtime.

## Credits

[Peixu Yan](https://github.com/imxiaoker) wrote the Lean formalization. [Haoyu Pan](https://github.com/pphy96826-coder/Renju) supplied the H8 attack book v80 and the [H9 defense certificate](https://github.com/pphy96826-coder/Renju/releases/tag/h9-b33-v1). This project re-encodes the data, groups symmetric positions and checks the resulting segments. The source data carry a [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license. The upstream checker is licensed under [GPL-3.0-only](https://github.com/pphy96826-coder/Renju/blob/35d8663935fb2906284708faebc438ab7c295869/LICENSE). See the [original project](https://github.com/pphy96826-coder/Renju/tree/35d8663935fb2906284708faebc438ab7c295869/lower) for the complete source tree.

The copy of [v1.1.0](https://github.com/imxiaoker/renju-15x15-proof/releases/tag/v1.1.0) in `exact35\formal\UpperProof` contains the original Lean code and strategy data. Its README and the [original account of the C++ replay](exact35/upstream/PROOF.md) both predate the Lean lower bound.
