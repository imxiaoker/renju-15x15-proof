[中文](validation.md) · [English](validation.en.md) · [Project overview](../README.en.md)

# Verification record for the 35-ply Renju bound

On 2026-12-16, Lean accepted all three theorems in [Upper.lean](../Upper.lean). `upper35` expresses the bound recursively in the remaining plies. `renju35` states it in terms of board coordinates and forbidden moves. `strategy35` establishes that a single Black strategy wins against every legal White strategy.

The game starts on an empty 15 × 15 board with Black at H8. Black is subject to the forbidden-move rules. Neither player may swap colors or pass. The bound counts stones of both colors, including the opening and winning moves. The proof leaves the minimum winning length open and does not address other opening protocols.

## Environment and results

The run used Windows x64, Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Lake 5.0.0-src+611c117 and Python 3.12.10. All times are UTC+8.

| Check | Result | Record |
| --- | --- | --- |
| Book conversion and edge comparison | All 35 files matched their regenerated versions byte for byte. The comparison covered 1,143,863 reachable nonzero IDs. | [source-comparison.txt](source-comparison.txt) |
| Clean build of the general proofs | All 61 Lake jobs completed. | [clean-core.txt](clean-core.txt) |
| Certificate computations | All 35 classes passed. Checking each actual orientation covered 224 White 2 points and 49,728 White 2 and White 4 pairs. | [cases.csv](cases.csv) |
| Final module build | Lake reported 212 jobs completed. The full verification command exited with code 0. | [reproduction.txt](reproduction.txt) |
| Declarations and axiom dependencies | The audit checked 525 project theorems, 35 native computation declarations and 34,133,897 bytes of embedded book data. | [audit.txt](audit.txt) |
| Kernel replay | `lake env leanchecker --fresh -v Upper` exited with code 0. | [replay.txt](replay.txt) |
| Rules and invalid inputs | All 16,008 targeted and randomized rule comparisons and 18 boundary and book mutation tests passed. | [regression.txt](regression.txt) |
| Importing the results | [tests/Use.lean](../tests/Use.lean) imported `Upper`, checked all three theorem types with `#check`, verified two examples and listed dependencies of six general results with `#print axioms`. | [use.txt](use.txt) |

[proof.sha256](proof.sha256) records the digests of 57 files covering the proof sources, audit program and build configuration. See [SHA256SUMS](../data/SHA256SUMS) and [data provenance](../data/PROVENANCE.en.md) for the book digests and conversion procedure. The comparison log uses `<upstream>` for the repository root at the pinned commit, for example `../upstream-renju`.

## Build and timing

**Certificate computations**

The main project completed all 35 computations between 20:58:02 and 21:44:01, an interval of 45 minutes 59 seconds. Memory pressure led to cancellation of some initial jobs. Subsequent batches used a concurrency limit based on available commit memory. All canceled jobs passed on rerun. [cases.csv](cases.csv) lists only the successful builds. The `setup_local` and `olean_local` columns give the last write times of the respective setup file and compiled module. Their difference approximates the duration of each job. Lake’s timings may include waiting for other jobs in the same batch.

**General proofs**

The following command rebuilt only the general modules in a separate copy without a build cache. All 35 certificate computations took place in the main project.

```sh
lake build Renju:shared Cases.Backend:dynlib Upper.Entry Upper.Strategy
```

**Final verification**

From 21:44:04 to 21:46:35, the following command reused the 35 completed computations, built the final theorems and ran the dependency audit, kernel replay and regression tests. This interval excludes the original certificate computations. [audit.txt](audit.txt) and [replay.txt](replay.txt) are excerpts from the [full output](reproduction.txt).

```sh
python tools/build.py -j 4 --group 4 --logs logs/release
```

## Axiom dependencies and scope of replay

[Audit.lean](../Audit.lean) inspects compiled declarations and uses `#print axioms` to list the dependencies of the three final theorems. Each theorem depends on the same set of axioms, comprising `propext`, `Classical.choice`, `Quot.sound` and 35 `native_decide` results, one per book. Sixteen key results, including the theorem covering all White 2 points, rely only on subsets of the three standard axioms.

`leanchecker --fresh` replays declarations in an empty environment. It accepts the native computation results as axioms without recomputing them. The certificate computations therefore still require trust in the Lean compiler and native runtime. Regression tests, conversion software and execution logs play no role in the logical derivation.
