"""Pin this release's proof sources. Logical dependency checking is in Audit.lean."""
import hashlib
from pathlib import Path
import re

BASE = Path(__file__).resolve().parents[1]


def files():
    result = [
        BASE / p for p in ("lean-toolchain", "lakefile.lean", "lake-manifest.json",
                           "Renju.lean", "Cases.lean", "Upper.lean", "Audit.lean")
    ]
    for folder in ("Renju", "Upper", "Cases"):
        result.extend((BASE / folder).glob("*.lean"))
    return sorted(result, key=lambda p: p.relative_to(BASE).as_posix())


def inventory():
    return "".join(
        hashlib.sha256(f.read_bytes()).hexdigest() + "  " + f.relative_to(BASE).as_posix() + "\n"
        for f in files()
    )


def main():
    pinned = (BASE / "records/proof.sha256").read_text(encoding="ascii")
    if inventory() != pinned:
        raise SystemExit("Source digest mismatch, see records/proof.sha256")
    names = []
    blocked = re.compile(
        r"\b(sorry|admit|axiom|unsafe|partial|implemented_by|extern|reduceBool|ofReduceBool|"
        r"ofReduceNat|sorryAx|trustCompiler)\b|decide\s+\+native")
    for f in files():
        if f.suffix != ".lean" or f.name == "Audit.lean":
            continue
        text = f.read_text(encoding="utf-8")
        match = blocked.search(text)
        if match:
            raise ValueError(f"unexpected {match[0]!r} in {f}")
        count = len(re.findall(r"\bnative_decide\b", text))
        book = f.parent.name == "Cases" and re.fullmatch(r"[A-H][0-9]+", f.stem)
        if count != int(bool(book)):
            raise ValueError(f"unexpected number of native decisions in {f}")
        if book:
            names.append(f.stem)
    if len(set(names)) != 35:
        raise ValueError("incorrect case inventory")
    print(f"PASS {len(files())} pinned Lean and project files, "
          f"{len(names)} case proofs with one native_decide each")
    print("PASS source screen, no forbidden tokens in theorem sources")


if __name__ == "__main__":
    main()
