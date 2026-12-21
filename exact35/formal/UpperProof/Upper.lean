import Upper.Entry
import Upper.Strategy
import Cases

/-! Combine the 35 attack books to prove the upper bound. -/
open Renju

namespace Renju

/-- Book orientations paired with the corresponding White replies to H8. -/
def allEntries : List Choices :=
  [Cases.A15.entries, Cases.B15.entries, Cases.C15.entries, Cases.D15.entries,
   Cases.E15.entries, Cases.F15.entries, Cases.G15.entries, Cases.H15.entries,
   Cases.B14.entries, Cases.C14.entries, Cases.D14.entries, Cases.E14.entries,
   Cases.F14.entries, Cases.G14.entries, Cases.H14.entries, Cases.C13.entries,
   Cases.D13.entries, Cases.E13.entries, Cases.F13.entries, Cases.G13.entries,
   Cases.H13.entries, Cases.D12.entries, Cases.E12.entries, Cases.F12.entries,
   Cases.G12.entries, Cases.H12.entries, Cases.E11.entries, Cases.F11.entries,
   Cases.G11.entries, Cases.H11.entries, Cases.F10.entries, Cases.G10.entries,
   Cases.H10.entries, Cases.G9.entries, Cases.H9.entries]

/-- The kernel checks that the entries used by the books cover exactly the 224 points other
than H8. -/
theorem fullBoard : union allEntries = free center 0 := by decide +kernel

end Renju

/-- Opening at H8, Black can force an exact five by ply 35 without swaps or passes. -/
theorem upper35 : Renju.Upper35 := by
  apply reduce35 allEntries fullBoard
  simp only [allEntries, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨accepted Cases.A15.checked, accepted Cases.B15.checked,
   accepted Cases.C15.checked, accepted Cases.D15.checked,
   accepted Cases.E15.checked, accepted Cases.F15.checked,
   accepted Cases.G15.checked, accepted Cases.H15.checked,
   accepted Cases.B14.checked, accepted Cases.C14.checked,
   accepted Cases.D14.checked, accepted Cases.E14.checked,
   accepted Cases.F14.checked, accepted Cases.G14.checked,
   accepted Cases.H14.checked, accepted Cases.C13.checked,
   accepted Cases.D13.checked, accepted Cases.E13.checked,
   accepted Cases.F13.checked, accepted Cases.G13.checked,
   accepted Cases.H13.checked, accepted Cases.D12.checked,
   accepted Cases.E12.checked, accepted Cases.F12.checked,
   accepted Cases.G12.checked, accepted Cases.H12.checked,
   accepted Cases.E11.checked, accepted Cases.F11.checked,
   accepted Cases.G11.checked, accepted Cases.H11.checked,
   accepted Cases.F10.checked, accepted Cases.G10.checked,
   accepted Cases.H10.checked, accepted Cases.G9.checked,
   accepted Cases.H9.checked⟩

/-- The same 35-ply bound in board coordinates with the recursive foul rule. -/
theorem renju35 : Renju.Game.WinWithin 35 .black 0 0 :=
  (Renju.Game.bw_iff 35 .black 0 0 (by decide)).mp upper35

open Renju.Game

/-- One board-based Black policy wins by ply 35 even against White replies that use the
entire history. -/
theorem strategy35 :
    ∃ σ : Policy, σ 0 0 = (7,7) ∧ ∀ τ : Reply, Permitted τ →
      ∃ t, t ≤ 35 ∧ t % 2 = 1 ∧ EndsInFive σ τ [] .black 0 0 t :=
  from_empty renju35
