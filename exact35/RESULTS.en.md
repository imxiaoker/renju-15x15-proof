[中文](RESULTS.md)　[Overview](README.en.md)　[Reproduction](REPRODUCE.en.md)

# Verification record

The empty-board proof passed kernel replay at 22:52 China Standard Time on 20 December 2026, using Lean 4.36.0 on Windows x64.

[Exact.lean](formal/Exact.lean) and [AfterH9.lean](formal/AfterH9.lean) both passed kernel replay. With Black opening at H8, the shortest forced win takes 35 plies from the empty board. After White replies at H9, G8, I8 or H7, it takes 33 more plies.

## White's defense through ply 33

Reflection across the H file fixes H8 and H9. At ply 3 Black has 223 choices, 13 of them on that file. The other 210 form 105 pairs. That leaves 118 representatives. Once White has chosen a fourth move for each, Black still has 221 choices at ply 5.

| What was counted | Count |
|---|---:|
| Pairs of Black moves at plies 3 and 5 | 223 × 221 = 49,283 |
| Pairs with a representative move at ply 3 | 118 × 221 = 26,078 |
| Distinct positions up to symmetry after ply 6 | 17,664 |
| Uncovered representative prefixes | 0 |

For example, `H8 H9 I9 G7 I7 G9` and `H8 H9 I7 G9 I9 G7` leave every stone of each color on the same point. White still has to defend against 14 Black turns in either case, from ply 7 through ply 33. One proof covers both lines.

The [symmetry theorem](formal/Lower/SymmetryCoverage.lean) allows whole-board rotations and reflections. Reuse requires both sets of stones to match. Each [segment](formal/Lower/Parts.lean) may cite only a checked position with fewer Black turns left. The [assembly proof](formal/Proofs/Solutions.lean) puts the opening moves back and establishes the defense for all 16 Black turns after H9.

## Native computations

The [axiom list](records/Exact.log) counts each name once. The lower bound `lower35` and White's strategy theorem `through34` depend on the same 17,306 native results.

| Check | Native axioms |
|---|---:|
| Opening conditions and White's moves at plies 4 and 6 | 1 |
| Batches covering 5,310 whole subtrees | 469 |
| Segments for the other 12,354 roots | 16,657 |
| Two checks per group for 89 groups, one for dependencies and one for roots | 178 |
| Coverage of all representative prefixes | 1 |

The upper bound `renju35` uses 35 other results. Lean checked that the two sets are disjoint. The theorems `sharp35` and `optimalPair` each use 17,341 native results. The [opening corollary](records/AfterH9.log) adds no axioms.

The other axioms are `propext`, `Classical.choice` and `Quot.sound`. During replay, `leanchecker --fresh` accepts the results of `native_decide` as axioms. Recomputing them requires a build from the certificates and trust in the Lean compiler and native runtime.

## Inputs

- Upper bound by Peixu Yan, [v1.1.0](https://github.com/imxiaoker/renju-15x15-proof/releases/tag/v1.1.0).
- Lower bound from pphy96826-coder, [h9-b33-v1](https://github.com/pphy96826-coder/Renju/releases/tag/h9-b33-v1) at [commit 35d8663](https://github.com/pphy96826-coder/Renju/tree/35d8663935fb2906284708faebc438ab7c295869/lower).

All 258 volumes matched their SHA-256 digests. They total 8,201,847,564 bytes. The [lower manifest](formal/data/manifest.json) has SHA-256 `8666c72648cd5b2915e1143a21fb95bd67354cd388869c224982a6b882974549`.

The [C++ replay](records/local-replay.json) visited 75,106,161,192 nodes. The counts for all 118 branches, all 223 fourth-move replies and all 26,078 sixth-move entries matched the published records. [Lean](records/Exact.json) reused subtrees, leaving 46,672,368,453 certificate nodes. Both figures count occurrences, so a position can contribute more than once.
