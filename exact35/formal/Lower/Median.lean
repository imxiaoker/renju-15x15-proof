import Lower.Reader

namespace Renju.Lower.Median
open Reader
set_option maxHeartbeats 0

def advice : ByteArray := book% "data/N9-N6.bin"
def root := offset advice (advice.size - 4)
def black := bit 112 ||| bit 103 ||| bit 148
def white := bit 97 ||| bit 96 ||| bit 98

theorem checked : walk advice 14 root black white = true := by native_decide

/-- Every legal Black continuation after H8 H9 N9 G9 N6 I9 is defended
through Black 33. This discharges one instance of AfterSix, not all of them. -/
theorem through33 : Holds 14 (B6 103 148) (W6 103 148) := by
  have eq : W6 103 148 = white := by native_decide
  rw [eq]
  exact sound advice 14 root black white checked

theorem atPosition {n : Nat} (le : n ≤ 28) : ¬ Game.WinWithin n .black black white := by
  have h := sound advice 14 root black white checked
  exact fun win => reject h le ((Game.bw_iff n .black black white (by decide +kernel)).mpr win)

end Renju.Lower.Median
