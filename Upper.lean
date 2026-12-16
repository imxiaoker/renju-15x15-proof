import Upper.Entry
import Upper.Strategy
import Cases

/-! The final theorem, with all physical orientations checked on the board. -/
open Renju

namespace Renju

/-- Physical White 2 locations from the 35 books. -/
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

/-- Coverage is decided by the kernel on the explicit 224-cell set.
The computed entries are the very same definitions used in the book checks. -/
theorem fullBoard : union allEntries = free center 0 := by decide +kernel

end Renju

/-- Black can force a legal exact five by ply 35 inclusive from the empty
board, with the first move at H8, no exchange and no passing. -/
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

/-- The same bound with quantified board coordinates, exact lines and the
well-founded recursive definition of forbidden threes. -/
theorem renju35 : Renju.Game.WinWithin 35 .black 0 0 :=
  (Renju.Game.bw_iff 35 .black 0 0 (by decide)).mp upper35

open Renju.Game

/-- A board-only Black strategy, winning against every permitted White
strategy, including strategies that observe the entire history. -/
theorem strategy35 :
    ∃ σ : Policy, σ 0 0 = (7,7) ∧ ∀ τ : Reply, Permitted τ →
      ∃ t, t ≤ 35 ∧ t % 2 = 1 ∧ EndsInFive σ τ [] .black 0 0 t :=
  from_empty renju35
