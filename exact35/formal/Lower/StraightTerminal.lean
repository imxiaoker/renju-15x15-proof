import Lower.StraightDefense
import Lower.Transitions

/-! Direct interfaces for the replay checker. Tag 253 applies at rank zero.
Tag 248 permits zero or one omitted Black stone, excluding the cells computed
by the extra-stone check and those banned by the immediate-win check. -/
namespace Renju.Lower.Straight
open Seg

theorem room_of_width {B W r : Nat} (width : Width B W 3 r) : Room B W := by
  intro b w c
  apply gap
  have := width.openCells
  have := mass_add B b
  have := mass_add (B ||| bit b) c
  have := mass_add W w
  omega

theorem covers253 {B W : Nat} {s : Hist} {g : Bundle}
    (gs : s.Good B W) (width : Width B W 3 0)
    (safe : NoFive B W 0 g.toGuard) (ok : quiet3 s B W = true) :
    Covers 3 B W 0 g.toGuard := by
  intro xs f
  have nil : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero f.size)
  subst xs
  exact quiet3_sound gs width.black width.sep (safe [] f) (room_of_width width) ok

theorem covers248 {B W banned : Nat} {s : Hist} {g : Bundle}
    (gs : s.Good B W) (width : Width B W 3 1)
    (safe : NoFive B W 1 g.toGuard) (ok : quietExtra s B W = some banned) :
    Covers 3 B W 1 (g.meet ⟨banned,0,0,0⟩).toGuard := by
  intro xs f
  obtain ⟨base,extra⟩ := Bundle.fits_meet_iff.mp f
  have now := safe xs base
  have space := room_of_width (width.real base)
  cases xs with
  | nil =>
    exact quiet3_sound gs width.black width.sep now space (quietExtra_base ok)
  | cons u rest =>
    have n := base.size
    rw [List.length_cons] at n
    have nil : rest = [] := List.length_eq_zero_iff.mp (by omega)
    subst rest
    have out : banned.testBit u = false :=
      (Bundle.accepts_iff.mp extra.ok).1 u (by simp)
    exact quietExtra_sound gs width.black width.sep now space
      (base.free u (by simp)) ok out

end Renju.Lower.Straight
