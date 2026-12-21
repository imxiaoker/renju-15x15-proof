import Renju.Rules
import Renju.Lines

/-!
Each descent through the attack book spends one Black move and one White reply. The
remaining plies bound the recursion even if the addresses form a cycle.
-/
namespace Renju

/-- Map a book coordinate to the board. Checking the moves there avoids a separate proof that
the map preserves lines. -/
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

/-- Arguments in order are the book address, Black stones, fixed White stones and possible
locations of one more White stone. -/
abbrev CheckStep := Nat → Nat → Nat → Nat → Bool

/-- White plays at `w`, ruling it out as the earlier stone's location. -/
def explicitReply (step : CheckStep) (p B W X w : Nat) : Bool :=
  let T := W ||| bit w
  if X == 0 then step p B T 0 else
    withRest X w fun Y => step p B T Y

/-- `R` holds the replies left for the default branch. Address zero requires an exact five on
Black's next move. -/
def defaults (step : CheckStep) (p B W X R : Nat) : Bool :=
  if R == 0 then true else
  if p == 0 then finish (wins B &&& free B W) X R else
  if X == 0 then step p B W R else
    every X fun x => withRest R x fun Y => step p B (W ||| bit x) Y

/-- Remove each checked exception from `R`. Skip points already absent and send the remaining
replies to the default branch. -/
def cover (c : Book) (step : CheckStep) (p B W X : Nat) : Nat → Nat → Nat → Bool
  | 0, _, R => defaults step p B W X R
  | n+1, q, R =>
    let w := loc c q
    if R.testBit w then
      explicitReply step (addr c (q+1)) B W X w &&
      cover c step p B W X n (q+4) (R ^^^ bit w)
    else cover c step p B W X n (q+4) R

/-- `visit c n` allows at most `2*n+1` plies. The default at address zero checks the final
Black move. -/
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

/-- After H8 and White's reply at `w`, the 33 remaining plies include Black's winning move. -/
def check (data : ByteArray) (turn w : Nat) : Bool :=
  decide (w < 225) && w != 112 &&
    visit (mkBook data turn) 16 1 center (bit w) 0

end Renju
