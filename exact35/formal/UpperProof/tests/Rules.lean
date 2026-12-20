import Cases.Backend

/-!
Cross-check the unoptimized and optimized forbidden-move evaluators against
an independently implemented directional referee. Produce the input using
`python -B tests/rules.py`, then run this file with the optional input path.
No generated cases or benchmark results are imported by the proof.
-/
open Renju
#print axioms safe_sound
#print axioms foul
#print axioms fastSafe_eq

def checkRules (path : String) : IO Unit := do
  let mut fives := 0
  let mut sixes := 0
  let mut straights := 0
  for b in [:225] do
    let g := Forbidden.geometry b
    fives := fives + g.fives.length
    sixes := sixes + g.sixes.length
    straights := straights + g.straights.length
  IO.println s!"Local windows: {fives} fives, {sixes} sixes, {straights} straights"
  if fives != 572 * 5 || sixes != 500 * 6 || straights != 500 * 4 then
    throw <| IO.userError "unexpected local geometry"
  let txt ← IO.FS.readFile path
  let mut count := 0
  for ln in txt.trimAscii.toString.splitOn "\n" do
    let some [B,W,X,b,k,s] := (ln.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw <| IO.userError s!"malformed line {ln}"
    let a := foul B W b
    let r := safe B W X b
    let t := fastSafe B W X b
    if a != (k == 1) || r != (s == 1) || t != (s == 1) || k > 1 || s > 1 then
      throw <| IO.userError s!"mismatch {ln}, got foul={a}, safe={r}, fastSafe={t}"
    count := count + 1
  if count != 16008 then throw <| IO.userError s!"expected 16008 cases, got {count}"
  IO.println s!"Passed {count} random and targeted cases"

def main (args : List String) : IO Unit :=
  checkRules (args.head?.getD "build-logs/rules.txt")
