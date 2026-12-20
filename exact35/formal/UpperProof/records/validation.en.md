[中文](validation.md) [English](validation.en.md) [Project overview](../README.en.md)

# Verification record for the 35-ply Renju bound

On 16 December 2026, Lean accepted `upper35`, `renju35` and `strategy35` in [Upper.lean](../Upper.lean). See the [project overview](../README.en.md) for the H8 opening rules and theorem statements.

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

[proof.sha256](proof.sha256) lists digests for 57 proof, audit and configuration files. See the [book manifest](../data/SHA256SUMS) and [data provenance notes](../data/PROVENANCE.en.md) for book digests and conversion steps.

## Build and timing

**Certificate computations**

The 35 computations ran from 20:58:02 to 21:44:01 (45 min 59 s), including retries at lower concurrency after memory pressure interrupted some initial jobs. [cases.csv](cases.csv) lists each job’s final successful build. The difference between `setup_local` and `olean_local`, the last write times of the setup file and compiled module, approximates the job duration. Lake’s timings may include waits for other jobs in the same batch.

**General proofs**

The following command built the general modules separately in a copy with no build cache.

```sh
lake build Renju:shared Cases.Backend:dynlib Upper.Entry Upper.Strategy
```

**Final verification**

Final verification ran from 21:44:04 to 21:46:35 (2 min 31 s). It reused the 35 completed computations, built the final theorems and ran the dependency audit, kernel replay and regression tests. [audit.txt](audit.txt) and [replay.txt](replay.txt) are excerpts from the [full output](reproduction.txt).

```sh
python tools/build.py -j 4 --group 4 --logs logs/release
```

## Axiom dependencies and scope of replay

[Audit.lean](../Audit.lean) uses `#print axioms` to list the dependencies of the three final theorems. Each depends on `propext`, `Classical.choice`, `Quot.sound` and the same 35 `native_decide` results, one per book. Sixteen key results, including coverage of all White 2 points, rely only on subsets of the three standard axioms.

`leanchecker --fresh` replays declarations in an empty environment. It accepts the 35 native results as axioms without recomputing them. These computations require trust in the Lean compiler and native runtime.
