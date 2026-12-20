import Renju.Embed

/-!
A compact representation of opaque advice for the checker. We only need
stored and fixed-code DEFLATE blocks. This is a total function into bytes,
not a claim that a compressed input is well formed. Its output is subject to
all the usual proof obligations. No file access occurs during evaluation.
-/
namespace Renju.Lower.Packed

@[inline] private def octet (a : ByteArray) (i : Nat) : Nat :=
  (a[i]?.getD 0).toNat

private def reverseN (x n : Nat) : Nat :=
  (List.range n).foldl (fun r i => r*2 + (x >>> i) % 2) 0

private def literals : Array (Nat × Nat) :=
  ((List.range 512).map fun z =>
    let v := reverseN z 9
    if v / 4 < 24 then (256 + v / 4,7)
    else if v / 2 < 192 then (v / 2 - 48,8)
    else if v / 2 < 200 then (v / 2 + 88,8)
    else (v - 256,9)).toArray

private def distances : Array Nat :=
  ((List.range 32).map (fun x => reverseN x 5)).toArray

@[inline] private def peek (a : ByteArray) (p : Nat) : Nat :=
  let i := p / 8
  (octet a i + 256 * octet a (i+1) + 65536 * octet a (i+2)) >>> (p%8)

/-- The first four bytes specify a size cap in big endian order. -/
def unpack (a : ByteArray) : ByteArray := Id.run do
  let size := ((octet a 0 * 256 + octet a 1) * 256 + octet a 2) * 256 + octet a 3
  if size > 16777216 then return ByteArray.empty
  let mut out := ByteArray.emptyWithCapacity size
  let mut p := 32
  let mut header := true
  let mut last := false
  for _ in [:a.size * 8 + 1] do
    if p >= a.size * 8 then return ByteArray.empty
    if header then
      let block := peek a p
      last := block % 2 == 1
      p := p + 3
      let kind := block / 2 % 4
      if kind == 0 then
        let i := (p + 7) / 8
        let n := octet a i + 256 * octet a (i+1)
        if n + octet a (i+2) + 256 * octet a (i+3) != 65535 ||
            out.size + n > size || i + 4 + n > a.size then return ByteArray.empty
        for j in [:n] do out := out.push (a[i+4+j]?.getD 0)
        p := (i + 4 + n) * 8
        if last then break
      else if kind == 1 then
        header := false
      else return ByteArray.empty
    else
      let (symbol,width) := literals[(peek a p) % 512]?.getD (0,0)
      p := p + width
      if symbol < 256 then
        if out.size >= size then return ByteArray.empty
        out := out.push symbol.toUInt8
      else if symbol == 256 then
        if last then break
        header := true
      else
        if symbol > 285 then return ByteArray.empty
        let extra := if symbol < 265 || symbol == 285 then 0 else (symbol - 261) / 4
        let n := if symbol < 265 then symbol - 254
          else if symbol == 285 then 258
          else ((4 + (symbol - 265) % 4) <<< extra) + 3 + peek a p % (1 <<< extra)
        p := p + extra
        let dcode := distances[(peek a p) % 32]?.getD 31
        if dcode > 29 then return ByteArray.empty
        p := p + 5
        let bits := dcode / 2 - 1
        let dist := if dcode < 4 then dcode + 1
          else ((2 + dcode % 2) <<< bits) + 1 + peek a p % (1 <<< bits)
        p := p + bits
        if out.size < dist || out.size + n > size then return ByteArray.empty
        for _ in [:n] do
          let v := out[out.size-dist]?.getD 0
          out := out.push v
  return if out.size == size && p <= a.size * 8 then out else ByteArray.empty

private def pack7 (a : ByteArray) : String := Id.run do
  let mut s := ""
  for i in [:(a.size * 8 + 6) / 7] do
    let p := 7 * i
    s := s.push (Char.ofNat (1 + peek a p % 128))
  return s

def read7 (s : String) : ByteArray :=
  let (a,_,_) := s.foldl (fun (a,v,n) c =>
    let w := v + ((c.toNat - 1) <<< n)
    if n + 7 < 8 then (a,w,n + 7)
    else (a.push w.toUInt8,w >>> 8,n - 1))
    (ByteArray.emptyWithCapacity s.utf8ByteSize,0,0)
  a

open Lean Elab

/-- Embed the quoted bits as a literal term. Only the elaborator reads a file. -/
elab "packed% " file:str : term => do
  let src ← IO.FS.realPath (← getFileName)
  let mut dir := src.parent.getD src
  for _ in [:16] do
    if ← (dir / "lakefile.lean").pathExists then
      let name := dir / file.getString
      let data ← IO.FS.readBinFile name
      let text := pack7 data
      unless read7 text == data do throwError "failed to encode {name}"
      return mkApp (mkConst ``unpack) (mkApp (mkConst ``read7) (mkStrLit text))
    dir := dir.parent.getD dir
  throwError "no lakefile.lean above {src}"

end Renju.Lower.Packed
