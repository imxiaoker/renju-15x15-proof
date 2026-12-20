import Lower.H35

namespace Renju.Lower.RawExamples
set_option maxHeartbeats 0

def k15 := book% "data/K15-I6.h35c"
def n9 := book% "data/N9-N6.h35c"

theorem k15_checked :
    Stream.check k15 14 (B6 10 143) (W6 10 143) 30 k15.size = true := by native_decide

theorem n9_checked :
    Stream.check n9 14 (B6 103 148) (W6 103 148) 31 n9.size = true := by native_decide

theorem first : Holds 14 (B6 10 143) (W6 10 143) := Stream.after_six k15_checked
theorem second : Holds 14 (B6 103 148) (W6 103 148) := Stream.after_six n9_checked

end Renju.Lower.RawExamples
