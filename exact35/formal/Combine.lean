import Upper
import Lower

namespace Renju.Lower

theorem currentBounds (d : Nat) : (Guaranteed d → 15 ≤ d) ∧ (35 ≤ d → Guaranteed d) := by
  constructor
  · exact fun win => Nat.le_of_not_lt fun h => lowerFifteen h ((guarantee_iff d).mp win)
  · exact fun le => (guarantee_iff d).mpr (mono le _ _ _ renju35)

/-- This theorem still requires a completed defense book. -/
theorem exactOfCompleteBook {book : Nat → Nat → Advice}
    (h : Complete book) (d : Nat) : Guaranteed d ↔ 35 ≤ d :=
  sharpOfBook renju35 h d

/-- The already verified positions need not be proved again. -/
theorem exactOfRemaining (h : Remaining) (d : Nat) : Guaranteed d ↔ 35 ≤ d :=
  (guarantee_iff d).trans (optimal renju35 (openings (afterRemaining h)) d)

end Renju.Lower
