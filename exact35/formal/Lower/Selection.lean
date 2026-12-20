import Lower.SymmetryCoverage
import Renju.Embed

/-! This small check certifies the choice of six-ply boards independently
of the check on each of the continuations. The final theorem checks the
actual concatenation again, without relying on the order of the plan. -/
namespace Renju.Lower.Selection

set_option maxHeartbeats 0

def keys : List Rows.Key := D4.decodeKeys (book% "data/selection.bin")

theorem counts :
    keys.length = 17664 ∧
    (D4.signatures keys).size = 17664 ∧
    representativeKeys.length = 26078 ∧
    (D4.expanded keys).length = 49283 := by native_decide

theorem covers : D4.complete keys = true := by native_decide

theorem sufficient (h : D4.Verified 14 keys) : Holds 16 B2 W2 :=
  representativeOpenings (D4.representatives h covers)

end Renju.Lower.Selection
