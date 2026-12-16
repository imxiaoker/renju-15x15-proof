import Renju.Rules
import Renju.Lines

/-!
# Statement of the problem

15 × 15, Black first at H8, alternating actual stones. No swaps, prescribed
opening triples, or passes. Both players' stones count toward the stated limit.
This specification has no reference to books, move generators or rankings.
Masks are little endian, index 15*r+c. Each board reachable from 0 consists
of disjoint subsets of the first 225 bits. -/
namespace Renju
inductive Side where
  | black | white

/-- The unrestricted choice of a vacant intersection. -/
def Vacant (B W p : Nat) : Prop :=
  p < 225 ∧ B.testBit p = false ∧ W.testBit p = false

/-- Black can force victory within the given number of remaining plies.
An exact five wins immediately, taking precedence over any simultaneous
foul. Otherwise every Black move must pass the recursive forbidden-move
test. On a White turn a filled board is *not* a win for Black. -/
def BW : Nat → Side → Nat → Nat → Prop
  | 0, _, _, _ => False
  | d+1, .black, B, W =>
      ∃ b, Vacant B W b ∧ (B = 0 → b = 112) ∧
        ((wins B).testBit b = true ∨
          (foul (B ||| bit b) W b = false ∧ BW d .white (B ||| bit b) W))
  | d+1, .white, B, W =>
      (∃ w, Vacant B W w) ∧
      ∀ w, Vacant B W w →
        whiteWin W w = false ∧ BW d .black B (W ||| bit w)

/-- The empty-board bound, including the first and last stones. -/
def Upper35 : Prop := BW 35 .black 0 0
end Renju
