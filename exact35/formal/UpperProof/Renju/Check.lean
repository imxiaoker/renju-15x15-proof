import Renju.Rules
import Renju.Lines

/-!
Finite certificates for Black. We deliberately ignore claimed depths.
Every address, move, orientation and default reply is untrusted. Only
the residual budget controls descent, including on a cyclic input.
-/
namespace Renju

/-- The book uses one of eight coordinate maps. Correctness does not
assume that the map preserves lines, is injective or even has a name:
all checks below are on the *actual* board. -/
def orient (turn i : Nat) : Nat :=
  let r := i / 15
  let c := i % 15
  let y := if turn.testBit 0 then c else r
  let x := if turn.testBit 0 then r else c
  (if turn.testBit 2 then 14 - y else y) * 15 +
    (if turn.testBit 1 then 14 - x else x)

structure Book where
  data : ByteArray
  map : Array Nat

def mkBook (bytes : ByteArray) (t : Nat) : Book :=
  ⟨bytes, (Array.range 225).map (orient t)⟩

@[inline] def byte (c : Book) (p : Nat) : Nat := (c.data[p]?.getD 0).toNat
@[inline] def addr (c : Book) (p : Nat) : Nat :=
  byte c p + 256 * byte c (p+1) + 65536 * byte c (p+2)

@[inline] def loc (c : Book) (p : Nat) : Nat :=
  c.map[byte c p]?.getD 225

/-- Address, Black stones, fixed White stones, domain of the one
unspecified White stone. -/
abbrev CheckStep := Nat → Nat → Nat → Nat → Bool

/-- Place a White stone at w. An older variable white stone cannot be there. -/
def explicitReply (step : CheckStep) (p B W X w : Nat) : Bool :=
  let T := W ||| bit w
  if X == 0 then step p B T 0 else
    withRest X w fun Y => step p B T Y

/-- R is the set of all White replies left after the exceptions.
Address 0 means that Black must now be able to win immediately. -/
def defaults (step : CheckStep) (p B W X R : Nat) : Bool :=
  if R == 0 then true else
  if p == 0 then finish (wins B &&& free B W) X R else
  if X == 0 then step p B W R else
    every X fun x => withRest R x fun Y => step p B (W ||| bit x) Y

/-- Each exception takes just one cell out of R. Coordinates outside the
current set have no effect. The residual set goes to the default branch. -/
def cover (c : Book) (step : CheckStep) (p B W X : Nat) : Nat → Nat → Nat → Bool
  | 0, _, R => defaults step p B W X R
  | n+1, q, R =>
    let w := loc c q
    if R.testBit w then
      explicitReply step (addr c (q+1)) B W X w &&
      cover c step p B W X n (q+4) (R ^^^ bit w)
    else cover c step p B W X n (q+4) R

/-- A Black node with at most 2*n+1 plies left. Only the special default
case can discharge the final one-ply obligation. -/
def visit (c : Book) : Nat → CheckStep
  | 0, _, _, _, _ => false
  | n+1, p, B, W, X =>
    let b := loc c p
    let T := B ||| bit b
    let R := free T W
    decide (b < 225) && !(B ||| W ||| X).testBit b &&
      safe T W X b && quiet T W X && reserve R X &&
      cover c (visit c n) (addr c (p+2)) T W X (byte c (p+1)) (p+5) R

def center : Nat := bit 112

/-- White has put stone 2 on w. Black still has 33 plies, including the
stone winning the game. -/
def check (data : ByteArray) (turn w : Nat) : Bool :=
  decide (w < 225) && w != 112 &&
    visit (mkBook data turn) 16 1 center (bit w) 0

end Renju
