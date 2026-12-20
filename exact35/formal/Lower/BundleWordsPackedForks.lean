import Lower.BundleWordsPacked
import Lower.StraightMasksPlay

/-! Compute marker 252's double replies without reconstructing a full
900-bit mask. Every affected window is projected with a native-word scan. -/
namespace Renju.Lower.WordsDirect.PackedForks
open Seg Seg.Spoilers
open WordsDirect.Position.Lanes (stone stone_eq cut cut_eq)

@[inline] private def through (w : Nat) : Words.Mask :=
  if w < 225 then Words.hits w else Words.Mask.pack (touched w)

private theorem through_eq (w : Nat) : through w = Words.Mask.pack (touched w) := by
  by_cases h : w < 225 <;> simp [through,h,Words.hits]

def replies (q : Words.Mask) (F w : Nat) : Nat :=
  without ((cut q (through w)).project &&& F) (stone w)

theorem replies_eq (t : Words.Hist) (F w : Nat) :
    replies t.rawH F w = destinations t.view F w := by
  rw [replies,through_eq,cut_eq,Words.Mask.project_eq,Words.Mask.block_pack,stone_eq]
  rfl

@[inline] private def score (F w D : Nat) : Nat × Nat :=
  let one := stone D.log2
  let rest := D ^^^ one
  if D != 0 && rest != 0 then
    let point := stone w
    let used := point ||| D
    let blocked := if rest ^^^ stone rest.log2 != 0 then point else used
    (without F blocked,used)
  else (0,0)

private theorem score_eq (F w D : Nat) : score F w D = fork F w D := by
  simp only [score,stone_eq,fork,twoEmpty]
  split
  · rename_i h
    rw [Bool.and_eq_true] at h
    simp only [h.1,h.2,Bool.true_and,ite_true]
  rename_i h
  exact (ite_eq_right h).symm

@[inline] private def includeFork (q : Words.Mask) (F w : Nat) (p : Nat × Nat) : Nat × Nat :=
  let e := score F w (replies q F w)
  (p.1 ||| e.1,p.2 ||| e.2)

def forks (t : Words.Hist) (F : Nat) : Nat × Nat :=
  Bundle.fold (repeatMask t.rawH &&& F) (includeFork t.rawH F) (0,0)

private def read (k : Bool) (p : Nat × Nat) := if k then p.1 else p.2

private theorem selected {B W w : Nat} {t : Words.Hist} (gt : t.view.Good W B)
    {P : Nat × Nat → Prop} (base : P (0,0)) :
    ((repeatMask t.rawH &&& free B W).testBit w = true →
      P (fork (free B W) w (destinations t.view (free B W) w))) ↔
    ((Seg.Spoilers.candidates t.view (free B W)).testBit w = true →
      P (fork (free B W) w (destinations t.view (free B W) w))) := by
  by_cases occupied : (free B W).testBit w = true
  · by_cases two : twoEmpty (destinations t.view (free B W) w) = true
    · obtain ⟨orig,fast⟩ := detected gt (free_iff.mp occupied) two
      simp [orig,fast,occupied,Nat.testBit_and]
    · simp [fork,two,base]
  · simp [Seg.Spoilers.candidates,Nat.testBit_and,occupied]

private theorem included (t : Words.Hist) (F : Nat) :
    includeFork t.rawH F = addFork t.view F := by
  funext w p
  rw [includeFork,replies_eq,score_eq]
  rfl

private theorem matched {B W : Nat} {t : Words.Hist} (gt : t.view.Good W B)
    (k : Bool) (x : Nat) :
    (read k (forks t (free B W))).testBit x = false ↔
    (read k (collectForks t.view (free B W))).testBit x = false := by
  let F := free B W
  have eval (m : Nat) := Bundle.fold_iff
    (P := fun p : Nat × Nat => (read k p).testBit x = false)
    (Q := fun w => (read k (fork F w (destinations t.view F w))).testBit x = false)
    (step := addFork t.view F)
    (fun i p => by cases k <;> simp [addFork,read,Nat.testBit_or]) m (0,0)
  rw [forks,included,collectForks,eval,eval]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro w
  apply forall_congr'
  intro _
  exact selected (w := w) gt (P := fun p => (read k p).testBit x = false)
    (by cases k <;> simp [read])

theorem forks_eq {B W : Nat} {t : Words.Hist} (gt : t.view.Good W B) :
    forks t (free B W) = collectForks t.view (free B W) := by
  have same (k : Bool) : read k (forks t (free B W)) =
      read k (collectForks t.view (free B W)) := by
    apply Nat.eq_of_testBit_eq
    intro x
    apply Bool.eq_iff_iff.mpr
    rw [← Bool.not_eq_false,← Bool.not_eq_false,matched gt]
  exact Prod.ext (same true) (same false)

def spoilers (s t : Words.Hist) (B W r : Nat) (m : Boundaries) : Nat × Bundle :=
  let F := free B W
  let exits := forks t F
  let high := (cut s.rawH m.unopposed).project
  (without F (without exits.1 high),WordsDirect.guard s m r exits.2 high)

theorem spoilers_eq {B W : Nat} {t : Words.Hist} (gt : t.view.Good W B)
    (s : Words.Hist) (r : Nat) (m : Boundaries) :
    spoilers s t B W r m = Seg.Filters.spoilers s.view t.view B W r m.view := by
  simp only [spoilers,cut_eq,Seg.Filters.spoilers,forks_eq gt,Repeated.eq gt,WordsDirect.guard_eq]
  rw [Words.Mask.project_eq,Words.Mask.block_view]
  rfl

end Renju.Lower.WordsDirect.PackedForks
