import Lower.DirectParts
import Lower.SegmentedExample

namespace Renju.Lower
theorem directExample : Parts.Checked SegmentedExample.jobs :=
  DirectParts.byData (data := SegmentedExample.data) (by native_decide)

#print axioms DirectParts.byData
#print axioms DirectParts.check_sound
#print axioms Parts.rows
end Renju.Lower
