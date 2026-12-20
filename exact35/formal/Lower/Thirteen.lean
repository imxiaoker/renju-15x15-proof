import Lower.Part00
import Lower.Part01
import Lower.Part02
import Lower.Part03
import Lower.Part04
import Lower.Part05
import Lower.Part06
import Lower.Part07
import Lower.Part08
import Lower.Part09
import Lower.Part10
import Lower.Part11
import Lower.Part12
import Lower.Part13
import Lower.Part14
import Lower.Part15

namespace Renju.Lower

theorem thirteenChecked : AfterSix 4 := by
  apply partition_sound
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact part00
  · exact part01
  · exact part02
  · exact part03
  · exact part04
  · exact part05
  · exact part06
  · exact part07
  · exact part08
  · exact part09
  · exact part10
  · exact part11
  · exact part12
  · exact part13
  · exact part14
  · exact part15

theorem throughThirteen : Holds 6 B2 W2 := openings thirteenChecked

theorem lowerFifteen {d : Nat} (hd : d < 15) : ¬ Game.WinWithin d .black 0 0 :=
  fromOpening throughThirteen (by omega)

end Renju.Lower
