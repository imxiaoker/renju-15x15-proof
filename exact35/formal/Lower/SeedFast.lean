import Lower.FastParts
import Lower.SegmentedExample
namespace Renju.Lower

theorem fastExample : Parts.Checked SegmentedExample.jobs :=
  FastParts.byData (data := SegmentedExample.data) (by native_decide)

#print axioms FastParts.byData
#print axioms FastParts.check_sound
#print axioms Parts.rows
end Renju.Lower
