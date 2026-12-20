import Lower.BundleWordsDirectViews

/-! A window in the White four-stone bucket is on the board and contains
no Black stones. Its empty points are obtained by deleting White stones
alone. The result equals the full projection on every valid histogram. -/
namespace Renju.Lower.WordsDirect
open Words (Mask)

namespace WhiteQuick

@[inline] def collect (s : Mask) : Nat :=
  s.fold (fun i a => if a == 0 then (Seg.line i).cells else a ||| (Seg.line i).cells) 0

theorem collect_eq (s : Mask) : collect s = s.project := by
  have step : (fun i (a : Nat) => if a == 0 then (Seg.line i).cells else a ||| (Seg.line i).cells)
      = (fun i (a : Nat) => a ||| Bundle.windows i) := by
    funext i a
    rw [Bundle.windows_eq]
    split
    · rename_i zero
      rw [beq_iff_eq] at zero
      rw [zero,Nat.zero_or]
    rfl
  rw [collect,step]
  rfl

private theorem validCell {i x : Nat} (hi : i < 900) (hv : (Seg.line i).valid = true)
    (mem : (Seg.line i).cells.testBit x = true) : x < 225 := by
  rw [Seg.get hi] at hv mem
  obtain ⟨j,rfl⟩ := Seg.mem_segment.mp ((Seg.marked _ _).mp mem)
  have inside := Seg.valid_inside (Nat.mod_lt _ (by decide)) (Seg.inside_iff.mp hv) j
  unfold Geometry.Inside at inside
  unfold Geometry.index
  omega

theorem remaining {s : Seg.Hist} {B W : Nat} (g : s.Good W B) :
    without (Bundle.project s.f) W = Bundle.project s.f &&& free B W := by
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [without_test,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',free_iff]
  apply and_congr_right
  intro mem
  obtain ⟨i,hi,active,cell⟩ := Bundle.project_iff.mp mem
  rw [Bundle.windows_eq] at cell
  have row := (g i hi 4 (by decide)).mp active
  exact ⟨fun v => ⟨validCell hi row.1 cell,Seg.disjoint.mp row.2.1 x cell,v⟩,
    fun v => v.2.2⟩

end WhiteQuick

def quickWhite (s : Words.Hist) (_B W : Nat) : Nat :=
  if s.rawF.isEmpty then 0 else without (WhiteQuick.collect s.rawF) W

theorem quickWhite_eq {s : Words.Hist} {B W : Nat} (g : s.view.Good W B) :
    quickWhite s B W = white s B W := by
  rw [quickWhite,white,WhiteQuick.collect_eq,Mask.project_eq]
  split
  · rfl
  exact WhiteQuick.remaining g

theorem quickWhite_wins {s : Words.Hist} {B W : Nat} (g : s.view.Good W B) :
    quickWhite s B W = Seg.winsForWhite s.view B W := by
  rw [quickWhite_eq g,white_eq]

end Renju.Lower.WordsDirect
