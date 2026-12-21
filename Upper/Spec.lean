import Renju.Rules
import Renju.Lines

/-!
# Counting plies from the empty board

Black opens at H8. Play then alternates without swaps, passes or
further opening restrictions. Each stone counts as one ply.

Bit `15*r+c` represents row `r`, column `c`, in each colour's mask.
-/
namespace Renju
inductive Side where
  | black | white

/-- A point on the board occupied by neither player. -/
def Vacant (B W p : Nat) : Prop :=
  p < 225 ∧ B.testBit p = false ∧ W.testBit p = false

/-- Black can force a win within the remaining plies. An exact five
takes precedence over a simultaneous foul. Otherwise Black must
pass the recursive foul test. On White's turn there must be a move,
and Black must still win after every legal reply. -/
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

/-- At most 35 plies, counting both the opening and the winning stone. -/
def Upper35 : Prop := BW 35 .black 0 0
end Renju
