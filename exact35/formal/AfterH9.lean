import Exact

/-! Remaining plies after White's first move. These results do not require
a particular choice of moves in the positional Black strategy. -/
namespace Renju.Lower
open Game

set_option maxHeartbeats 0

theorem afterAnyReply {w : Nat} (hw : Vacant (bit 112) 0 w) :
    WinWithin 33 .black (bit 112) (bit w) := by
  have h : BW 35 .black 0 0 := upper35
  rw [BW] at h
  obtain ⟨b, _, first, h⟩ := h
  have e := first rfl
  subst b
  rcases h with early | ⟨_,next⟩
  · have no : (wins 0).testBit 112 = false := by decide +kernel
    exact False.elim (Bool.false_ne_true (no.symm.trans early))
  rw [Nat.zero_or, BW] at next
  have h33 := (next.2 w hw).2
  rw [Nat.zero_or] at h33
  exact (bw_iff 33 .black _ _ (by decide +kernel)).mp h33

private theorem singleStone (t b : Nat) (hb : bit b < 2^225) :
    D4.reorient t (bit b) = bit (D4.point t b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← D4.point_inverse t i, D4.reorient_bit t hb, bit_test, bit_test]
  simp only [D4.point_eq]

private theorem defendedImage (t : Nat) :
    Holds 16 (bit (D4.point t 112)) (bit (D4.point t 97)) := by
  have hb : bit 112 < 2^225 := by decide +kernel
  have hw : bit 97 < 2^225 := by decide +kernel
  have g := (D4.holds_iff t hb hw).mp Solutions.defended
  rw [singleStone t 112 hb, singleStone t 97 hw] at g
  exact g

/-- H9, G8, I8 and H7 all attain the upper bound of 33 *further* plies. -/
theorem adjacentValue (d w : Nat) (hw : w = 97 ∨ w = 111 ∨ w = 113 ∨ w = 127) :
    WinWithin d .black (bit 112) (bit w) ↔ 33 ≤ d := by
  have legal : Vacant (bit 112) 0 w := by
    rcases hw with rfl | rfl | rfl | rfl <;> unfold Vacant <;> decide +kernel
  have safe : Holds 16 (bit 112) (bit w) := by
    rcases hw with rfl | rfl | rfl | rfl
    · exact Solutions.defended
    · exact defendedImage 4
    · exact defendedImage 5
    · exact defendedImage 2
  constructor
  · intro win
    have bw := (bw_iff d .black _ _ (by decide +kernel)).mpr win
    exact Nat.le_of_not_lt (fun lt => reject safe (d := d) (by omega) bw)
  · exact fun le => mono le _ _ _ (afterAnyReply legal)

theorem afterH9 (d : Nat) :
    WinWithin d .black (bit 112) (bit 97) ↔ 33 ≤ d :=
  adjacentValue d 97 (Or.inl rfl)

run_cmd do
  let known := Std.HashSet.ofList (← Lean.collectAxioms ``sharp35).toList
  for name in [``afterAnyReply, ``adjacentValue, ``afterH9] do
    for a in ← Lean.collectAxioms name do
      unless known.contains a do throwError "Additional axiom {a} in {name}"
    Lean.logInfo m!"{name} checked without additional axioms"

end Renju.Lower
