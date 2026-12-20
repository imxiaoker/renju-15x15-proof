import Lower.Reader

namespace Renju.Lower.Example
open Reader
set_option maxHeartbeats 0

def advice : ByteArray := book% "data/K15-I6.bin"
def root := offset advice (advice.size - 4)
def black := bit 112 ||| bit 10 ||| bit 143
def white := bit 97 ||| bit 98 ||| bit 96

theorem checked : walk advice 14 root black white = true := by native_decide

/-- Every legal Black continuation after H8 H9 K15 I9 I6 G9 is defended
through Black 33. This discharges one instance of AfterSix, not all of them. -/
theorem through33 : Holds 14 (B6 10 143) (W6 10 143) := by
  have eq : W6 10 143 = white := by native_decide
  rw [eq]
  exact sound advice 14 root black white checked

theorem atPosition {n : Nat} (le : n ≤ 28) : ¬ Game.WinWithin n .black black white := by
  have h := sound advice 14 root black white checked
  exact fun win => reject h le ((Game.bw_iff n .black black white (by decide +kernel)).mpr win)

end Renju.Lower.Example
