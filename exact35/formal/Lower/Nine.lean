import Lower.Endgame
namespace Renju.Lower

def checkSix (test : Nat → Nat → Bool) : Bool :=
  every (free B2 W2) fun b =>
    every (free (B4 b) (W4 b)) fun e => test (B6 b e) (W6 b e)

theorem checkSix_sound (test : Nat → Nat → Bool) {k : Nat}
    (sound : ∀ {B W}, test B W = true → Holds k B W) (h : checkSix test = true) :
    AfterSix k := by
  intro b vb e ve
  unfold checkSix at h
  have row := every_sound (x := b) h (free_iff.mpr vb)
  have col := every_sound (x := e) row (free_iff.mpr ve)
  exact sound col

theorem nineChecked : checkSix pair = true := by native_decide

theorem throughNine : Holds 4 B2 W2 :=
  openings (checkSix_sound pair pair_sound nineChecked)

theorem lowerEleven {d : Nat} (hd : d < 11) : ¬ Game.WinWithin d .black 0 0 :=
  fromOpening throughNine (by omega)

end Renju.Lower
