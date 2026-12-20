import Lower.Nine
import Lower.ThirdTurn

namespace Renju.Lower

set_option maxHeartbeats 0 in
theorem elevenChecked : checkSix thirdTurn = true := by native_decide

theorem throughEleven : Holds 5 B2 W2 :=
  openings (checkSix_sound thirdTurn thirdTurn_sound elevenChecked)

theorem lowerThirteen {d : Nat} (hd : d < 13) : ¬ Game.WinWithin d .black 0 0 :=
  fromOpening throughEleven (by omega)

end Renju.Lower
