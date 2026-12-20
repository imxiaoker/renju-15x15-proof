[中文](REPRODUCE.md)　[Overview](README.en.md)　[Verification record](RESULTS.en.md)

# Offline reproduction

Use Windows x64 with Lean 4.36.0, Lake, Python 3.12 and a 64-bit G++ compiler with C++17 support. Open PowerShell in the extracted project directory. The scripts use the Python standard library. Leave assertions enabled.

## Check the input files

Put the 258 XZ volumes from [h9-b33-v1](https://github.com/pphy96826-coder/Renju/releases/tag/h9-b33-v1) in `cache` under their original names. Leave them compressed. The reader decompresses the 111 GB of raw data in blocks.

```powershell
python -B formal\tools\rebuild.py --inspect
```

This checks the upstream files, the upper proof and the volumes present. The command can succeed with missing volumes. Look for `Checked 258 of 258` before starting the build. The [manifest](formal/data/manifest.json) lists digests for the volumes and their decompressed contents.

## Build the proof

```powershell
python -B formal\tools\rebuild.py --build-cache G:\Renju35-build --workers 8 --cpp
```

Choose an empty directory for the first run. The cache can be on another drive. On the original run the compressed segments occupied about 14.39 GB and the compiled branches and merged modules about 18.71 GB. Keep another 12 GB free on the cache drive during the build.

- `--workers 8` allows up to eight concurrent compilations of lower-bound segments. The upper build and the final merge run separately.
- `--cpp` also runs the upstream C++ replay. Omitting it still runs the Lean checks. The indexing step requires G++ in either case.
- To reuse a build of the same upper proof, add `--upper D:\renju35-lean`, substituting the project directory. The driver checks the Lean sources, toolchain version and books by digest.

The driver checks 5,310 whole subtrees, then processes the remaining 12,354 roots. Byte 247 marks a reference to another segment. Lean checks the remaining Black turns, both sets of stones and the dependencies. A [decoder in Lean](formal/Lower/Packed.lean) expands the compressed segments.

## Check the result

The full build checks the [empty-board result](formal/Exact.lean) and the [remaining plies after White's first move](formal/AfterH9.lean). Both modules must pass kernel replay. The logs go to `run\Segmented`. Compare them with the archived [Exact record](records/Exact.json) and [AfterH9 record](records/AfterH9.log).

```powershell
python -B formal\tools\progress.py
```

This command counts compiled modules. To resume an interrupted run, repeat the build command with the same source directory and cache. If you switch caches, use a fresh copy of the sources.

`Combine.lean`, `Pending.lean` and `status.py` cover early samples. Use `rebuild.py` for a full check of `Exact` and `AfterH9`.
