import Std

/-!
Number the board row by row from A15 at 0 to O1 at 224.
Bit `i` of a set records whether it contains point `i`.
-/
namespace Renju

def bit (i : Nat) : Nat := 1 <<< i
def sub (a b : Nat) : Prop := ∀ i, a.testBit i = true → b.testBit i = true

/-- `W` contains the fixed White stones. A nonempty `X` locates one more White stone
somewhere in `X`. -/
def Realizes (W X V : Nat) : Prop :=
  (X = 0 ∧ V = W) ∨ ∃ x : Nat, X.testBit x = true ∧ V = W ||| bit x

@[simp] theorem bit_test (x i : Nat) : (bit x).testBit i = decide (x = i) := by
  simp [bit, Nat.shiftLeft_eq, Nat.testBit_two_pow]

def without (s t : Nat) : Nat := s ^^^ (s &&& t)

@[simp] theorem without_test (s t i : Nat) :
    (without s t).testBit i = (s.testBit i && !t.testBit i) := by
  simp only [without, Nat.testBit_xor, Nat.testBit_and]
  cases s.testBit i <;> cases t.testBit i <;> rfl

def scanBits (f : Nat → Bool) : Nat → Nat → Bool
  | 0, s => s == 0
  | k+1, s =>
    if s == 0 then true else
    let i := s.log2
    f i && scanBits f k (s ^^^ bit i)

@[inline] def every (s : Nat) (f : Nat → Bool) : Bool := scanBits f 225 s

theorem scanBits_sound {f : Nat → Bool} {k s x : Nat}
    (h : scanBits f k s = true) (hx : s.testBit x = true) : f x = true := by
  induction k generalizing s with
  | zero =>
    simp [scanBits] at h
    simp [h] at hx
  | succ k ih =>
    by_cases hz : s = 0
    · simp [hz] at hx
    simp only [scanBits, beq_iff_eq, hz, ite_false, Bool.and_eq_true] at h
    by_cases he : s.log2 = x
    · exact he ▸ h.1
    · exact ih h.2 (by simp [Nat.testBit_xor, hx, he])

theorem every_sound {s : Nat} {f : Nat → Bool} {x : Nat}
    (h : every s f = true) (hx : s.testBit x = true) : f x = true :=
  scanBits_sound h hx

/-- The low 225 bits cover the board. -/
def boardMask : Nat := 2^225 - 1
@[inline] def free (B W : Nat) := without boardMask (B ||| W)

/-- At least one point of `s` survives any one placement in `X`. -/
@[inline] def reserve (s X : Nat) : Bool :=
  s != 0 && (!X.testBit s.log2 || (s ^^^ bit s.log2) != 0)

/-- Each reply in `R` must leave Black a win in `F`, even after accounting for the earlier
White stone in `X`, if any. -/
@[inline] def finish (F X R : Nat) : Bool :=
  if R == 0 then true else
  F != 0 &&
  let i := F.log2
  let rest := F ^^^ bit i
  (!R.testBit i || reserve rest X) && (!X.testBit i || reserve rest R)

/-- Apply `f` to the remaining points only if removing `x` leaves any. -/
@[inline] def withRest (R : Nat) (x : Nat) (f : Nat → Bool) : Bool :=
  let Y := without R (bit x)
  Y == 0 || f Y

end Renju
