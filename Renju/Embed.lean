import Lean.Elab.BuiltinTerm
import Lean.Elab.Tactic.Basic
import Lean.Elab.Tactic.Decide

namespace Renju

/-- Adding one to each byte gives code points U+0001 through U+0100. The book fits in one
string with no NUL characters. -/
private def bookString (data : ByteArray) : String :=
  data.foldl (fun acc x => acc.push (Char.ofNat (x.toNat + 1))) ""

/-- Recover the bytes from the string. The checker validates the resulting book. -/
def decodeBook (text : String) : ByteArray :=
  text.foldl (fun acc c => acc.push (c.toNat - 1).toUInt8)
    (ByteArray.emptyWithCapacity text.utf8ByteSize)

open Lean Elab

/-- Resolve the file name relative to the nearest enclosing `lakefile.lean`. Elaboration
reads the file once and embeds its contents in the term. -/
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
