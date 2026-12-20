import Lower.Completed
import Lower.Inventory

namespace Renju.Lower
open Rows

def pending := leftAfter doneKeys

set_option maxHeartbeats 0 in
theorem counts : allKeys.length = 49283 ∧ pending.length = 49212 := by native_decide

def Remaining : Prop :=
  ∀ x ∈ pending, Holds 14 (B6 x.1 x.2) (W6 x.1 x.2)

theorem afterRemaining (h : Remaining) : AfterSix 14 :=
  Rows.remaining done fun b v e w n => h (b,e) (leftAfter_iff.mpr ⟨v,w,n⟩)

end Renju.Lower
