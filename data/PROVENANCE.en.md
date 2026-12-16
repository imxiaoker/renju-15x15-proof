[中文](PROVENANCE.md) [English](PROVENANCE.en.md) [Project overview](../README.en.md)

# Sources and encoding of the H8 v80 proof book

## Original strategy and license

The strategy comes from [H8 v80 by pphy96826-coder](https://github.com/pphy96826-coder/Renju) at commit [f19fe9375dfe5fbef5b61722b6fccf0f656913cc](https://github.com/pphy96826-coder/Renju/tree/f19fe9375dfe5fbef5b61722b6fccf0f656913cc). The data retain the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license. See the [license text](CC-BY-4.0.txt) and [upstream attribution](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/README.md).

The upstream [strategy compiler](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/viewer/README.md) converted 62 certificate volumes into a web strategy. Packing and edge comparison read the JSON opening table and compressed strategy file directly. For each representative White reply, the packer extracts the reachable subgraph, reorders records, rewrites addresses and drops the original ply counts. The [independent verification report](../verification/README.en.md) covers replay of the 62 volumes.

| Upstream input | SHA-256 |
| --- | --- |
| [docs/index.html](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/docs/index.html) | `0e2b0735f3e105faad7864e5977238630791d373d7a0bf861f3267c3d1c550bd` |
| [docs/strategy.h8](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/docs/strategy.h8) | `3a0a52e8db9bac70dc1073d5ccc5c5bb8696743edba8b2802e1f8ed25aa709b7` |
| Decompressed `strategy.h8`, 26,080,359 bytes | `21f0c8b18f43e6bc501d577aded789bfed6b76fa2b10842db0ae056f8e1b6081` |

## Books and opening coverage

Black plays H8 on ply 1. White 2, Black 3 and White 4 denote plies 2, 3 and 4 of the game. For each of the 35 representative White 2 points, [index.csv](index.csv) lists the Black 3 response, file size, record count and digest. The 35 books contain 34,133,897 bytes and 2,072,698 records, including one new Black 3 root per book. Branches within a book can share successors. An upstream record can occur in several books.

The upstream strategy has 1,148,137 entries. ID 0 denotes an immediate win on Black’s next move. The White 4 branches for the representatives reach 1,143,863 distinct nonzero IDs, leaving 4,273 entries unused.

[orientations.csv](orientations.csv) lists the representative, orientation code and Black 3 response for each of the 224 White 2 points. From low to high, the three bits control transposition, left–right reflection and top–bottom reflection. If several orientations map the representative to the same point, the smallest code determines Black 3 and stays fixed throughout the game. Fourteen classes have 4 orientations each and 21 have 8 each. The 222 vacant points after Black 3 give 224 × 222 = 49,728 White 2 and White 4 pairs.

[SHA256SUMS](SHA256SUMS) covers the 35 binary files, the index and the license text. The SHA-256 digest of the manifest itself is `d8aeba32e4a2f25aa2b75565e3f68541ae47129d02f3b3706b6263bddf577fab`.

## Binary format

Board indices run row by row from the upper left, with A15 at 0, H8 at 112 and O1 at 224. Byte 0 is zero padding. The Black 3 root begins at byte offset 1. Addresses are unsigned, three-byte little-endian offsets from the start of the file.

| Record field | Bytes | Meaning |
| --- | ---: | --- |
| Black move | 1 | Board index of Black’s move |
| Exception count `n` | 1 | Number of White replies listed separately |
| Default address | 3 | Common successor for legal replies absent from the table |
| Exception table | `4 × n` | Each entry stores a one-byte White point and a three-byte successor address |

The root exception table starts at offset 6 and lists all 222 White 4 points. The first record after the root starts at offset 894. A nonzero address points to a Black move record. A zero default address requires the checker to establish an immediate exact five for Black after every remaining legal White reply.

## Reproducing the checks

From the project root, run these commands to check the books and Lean case files and estimate the workload. The scripts use only the standard library of Python 3.10 or later.

```sh
python tools/audit_books.py
python tools/generate_cases.py --check
python tools/estimate_cases.py
```

[forecast.csv](forecast.csv) ranks the classes by estimated visits across all orientations. The estimate treats every explicit White reply as playable and ignores the possibility that later replies rule out candidate points for an earlier White stone. The estimated total is 483,450,352 visits.

To compare against the upstream strategy, check out the pinned revision in `../upstream-renju`.

```sh
git clone https://github.com/pphy96826-coder/Renju.git ../upstream-renju
git -C ../upstream-renju checkout --detach f19fe9375dfe5fbef5b61722b6fccf0f656913cc
python tools/pack_books.py ../upstream-renju --check
python tools/audit_books.py --source ../upstream-renju
```

`pack_books.py` orders reachable records by upstream ID and compares the regenerated files byte for byte. `audit_books.py` independently checks record boundaries and addresses, then follows all 222 White 4 branches in each book to compare Black moves, White replies and successors. In the [comparison log](../records/source-comparison.txt), `<upstream>` denotes the upstream repository root.

To regenerate books or case modules, run `pack_books.py` or `generate_cases.py` respectively without `--check`, then start a clean build.

## Embedding the books in Lean

During elaboration, [`book%`](../Renju/Embed.lean) embeds each book as a string literal and checks the decoded bytes against the original file. The [checker](../Renju/Check.lean) follows the recorded addresses and checks the moves on the oriented board. See the [verification record](../records/validation.en.md) for certificate computations and axiom dependencies.
