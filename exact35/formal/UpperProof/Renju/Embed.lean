import Lean.Elab.BuiltinTerm
import Lean.Elab.Tactic.Basic
import Lean.Elab.Tactic.Decide

namespace Renju

/-- Encode each byte as U+0001 through U+0100. A book then fits in a
    single Lean string literal, with no zero code point or per-byte AST. -/
private def bookString (data : ByteArray) : String :=
  data.foldl (fun acc x => acc.push (Char.ofNat (x.toNat + 1))) ""

/-- Pure decoding for the actual certificate term. Invalid strings can
    produce arbitrary bytes, just like any other untrusted certificate. -/
def decodeBook (text : String) : ByteArray :=
  text.foldl (fun acc c => acc.push (c.toNat - 1).toUInt8)
    (ByteArray.emptyWithCapacity text.utf8ByteSize)

open Lean Elab

/-- Resolve names relative to the project containing the source file.
    Only elaboration reads the file. The term embeds the entire book,
    so subsequent proof checking does not perform IO. -/
elab "book% " file:str : term => do
  let src ← IO.FS.realPath (← getFileName)
  let mut dir := src.parent.getD src
  for _ in [:16] do
    if ← (dir / "lakefile.lean").pathExists then
      let name := dir / file.getString
      let data ← IO.FS.readBinFile name
      let text := bookString data
      unless decodeBook text == data do
        throwError "book encoding failed for {name}"
      return mkApp (mkConst ``decodeBook) (mkStrLit text)
    dir := dir.parent.getD dir
  throwError "book% could not locate lakefile.lean above {src}"

end Renju
