import Lower.BundleWordsDirectState
import Lower.BundleWordsFinalViews
import Lower.StraightMasksWords

/-! Window tests and projections for the last turns and hidden replies. -/
namespace Renju.Lower.WordsDirect
open Words (Mask)

def immediate (s : Words.Hist) (m : Boundaries) : Bool :=
  (s.rawF.block m.unopposed).isEmpty

theorem immediate_eq (s : Words.Hist) (m : Boundaries) :
    immediate s m = Seg.Filters.immediate s.view m.view := by
  rw [immediate,Mask.isEmpty_eq,Mask.block_view]
  rfl

def white (s : Words.Hist) (B W : Nat) : Nat :=
  if s.rawF.isEmpty then 0 else s.rawF.project &&& free B W

private theorem blank : Bundle.project 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff,Bundle.project_iff]
  simp

theorem white_eq (s : Words.Hist) (B W : Nat) :
    white s B W = Seg.winsForWhite s.view B W := by
  unfold white Seg.winsForWhite
  change _ = Bundle.project s.rawF.view &&& free B W
  rw [Mask.project_eq,Mask.isEmpty_eq]
  split
  · rename_i e
    rw [beq_iff_eq] at e
    rw [e,blank,Nat.zero_and]
  rfl

def safety (s : Words.Hist) (m : Boundaries) (r : Nat) : Bundle :=
  if r == 0 then .empty else
  ⟨(s.rawH.block m.unopposed).project,if r > 1 then s.t else 0,
    if r > 2 then s.o else 0,if r > 3 then s.z else 0⟩

theorem safety_eq (s : Words.Hist) (m : Boundaries) (r : Nat) :
    safety s m r = Seg.Filters.safety s.view m.view r := by
  unfold safety
  rw [Mask.project_eq,Mask.block_view]
  rfl

private def centers := Boundaries.tabulate Seg.Filters.inner

private def live (s : Mask) (m : Boundaries) (b : Nat) : Mask :=
  let active := s.block m.straight
  if b == 225 then active else
  active.block (if b < 225 then Boundaries.row centers b else Mask.pack (Seg.Filters.inner b))

private theorem live_eq (s : Mask) (m : Boundaries) (b : Nat) :
    (live s m b).view = s.view &&& Seg.Filters.live m.view b := by
  unfold live Seg.Filters.live
  split
  · exact Mask.block_view _ _
  by_cases h : b < 225
  · rw [ite_eq_left h,centers,Boundaries.row_ok _ h,Mask.block_pack,Mask.block_view,Nat.and_assoc]
    rfl
  rw [ite_eq_right h,Mask.block_pack,Mask.block_view,Nat.and_assoc]
  rfl

def pairClear (s : Words.Hist) (m : Boundaries) (b : Nat) :=
  (live s.rawH m b).isEmpty

theorem clear_eq (s : Words.Hist) (m : Boundaries) (b : Nat) :
    pairClear s m b = Seg.Filters.pairClear s.view m.view b := by
  rw [pairClear,Mask.isEmpty_eq,live_eq]
  rfl

def blockCells (s : Words.Hist) (m : Boundaries) (b : Nat) (tight : Bool) : Nat :=
  (live s.rawT m b).scan fun i => if tight then (Seg.line i).mid else (Seg.line i).cells

theorem blockCells_eq (s : Words.Hist) (m : Boundaries) (b : Nat) (tight : Bool) :
    blockCells s m b tight = Seg.Filters.blockCells s.view m.view b tight := by
  rw [blockCells,Mask.scan_eq,live_eq]
  rfl

def pairLimits (s : Words.Hist) (m : Boundaries) (r b : Nat) (tight : Bool) : Bundle :=
  if r == 0 then .empty else
    ⟨blockCells s m b tight,
      if r > 1 then (if b == 225 && !tight then s.o else (live s.rawO m b).view) else 0,
      if r > 2 then (if b == 225 then s.z else (live s.rawZ m b).view) else 0,0⟩

private theorem limits_eq (r a t u : Nat) :
    (if r == 0 then Bundle.empty else ⟨a,if r > 1 then t else 0,if r > 2 then u else 0,0⟩) =
      Seg.limits r a t u 0 := by simp [Seg.limits]

theorem pairLimits_eq (s : Words.Hist) (m : Boundaries) (r b : Nat) (tight : Bool) :
    pairLimits s m r b tight = Seg.Filters.pairLimits s.view m.view r b tight := by
  rw [pairLimits,blockCells_eq,live_eq,live_eq,limits_eq,Seg.Filters.pairLimits_eq]
  rfl

def guard (s : Words.Hist) (m : Boundaries) (r links high : Nat) : Bundle :=
  if r == 0 then .empty else
    ⟨high ||| (s.rawT.block m.unopposed).project ||| links,
      if r > 1 then s.o else 0,if r > 2 then s.z else 0,0⟩

theorem guard_eq (s : Words.Hist) (m : Boundaries) (r links : Nat) :
    guard s m r links (s.rawH.block m.unopposed).project =
      Seg.Filters.guard s.view m.view r links := by
  rw [guard,Mask.project_eq,Mask.block_view,Mask.project_eq,Mask.block_view,limits_eq]
  unfold Seg.Filters.guard
  split
  · rename_i e
    simp only [Seg.limits,e,ite_true]
  rfl

def spoilers (s t : Words.Hist) (B W r : Nat) (m : Boundaries) : Nat × Bundle :=
  let F := free B W
  let forks := Seg.Spoilers.Repeated.fast t.three F
  let high := (s.rawH.block m.unopposed).project
  (without F (without forks.1 high),guard s m r forks.2 high)

private theorem forks_eq (t : Words.Hist) (F : Nat) :
    Seg.Spoilers.Repeated.fast t.three F = Seg.Spoilers.Repeated.fast t.view F := rfl

theorem spoilers_eq (s t : Words.Hist) (B W r : Nat) (m : Boundaries) :
    spoilers s t B W r m = Seg.Filters.spoilers s.view t.view B W r m.view := by
  simp only [spoilers,Seg.Filters.spoilers,forks_eq,guard_eq]
  rw [Mask.project_eq,Mask.block_view]
  rfl

def sweep (s : Words.Hist) (m : Boundaries) (B W : Nat) : Bool :=
  Seg.Filters.checkReduced B W (!(s.rawH.block m.straight).isEmpty)
    (s.rawH.block m.unopposed) (s.rawT.block m.straight)

theorem sweep_sound {s : Words.Hist} {m : Boundaries} {B W : Nat} {g : Bundle}
    (gs : s.view.Good B W) (good : Seg.Filters.Good m.view B W)
    (width : Seg.Width B W 3 0) (safe : NoFive B W 0 g.toGuard)
    (ok : sweep s m B W = true) : Covers 3 B W 0 g.toGuard := by
  refine Seg.Filters.coversReduced gs good width safe ?_ ?_ ?_ ok
  · rw [Mask.isEmpty_eq,Mask.block_view]
    rfl
  · exact Mask.block_view _ _
  · exact Mask.block_view _ _

end Renju.Lower.WordsDirect
