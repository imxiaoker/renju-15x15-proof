import Lower.BundleWordsPackedForks

/-! At rank zero, marker 252 need only return the Black moves not covered
by any double exit. Intersecting the exceptional points avoids constructing
a full answer mask for each move and stops the geometric tests once all
points have been answered. -/
namespace Renju.Lower.WordsDirect.Unanswered
open Seg Seg.Spoilers
open Position.Lanes (stone stone_eq cut cut_eq)

private theorem xor_zero (a b : Nat) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have t := congrArg (fun v => v ^^^ b) h
    simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using t
  rintro rfl
  exact Nat.xor_self _

@[inline] private def reduce (D w current : Nat) : Nat :=
  let tail := D ^^^ stone D.log2
  if D != 0 && tail != 0 then
    let point := stone w
    if tail == stone tail.log2 then current &&& (point ||| D) else current &&& point
  else current

private theorem reduce_general {F b : Nat} (hit : F.testBit b = true) (D w a tail : Nat) :
    (if D != 0 && tail != 0 then
      if tail == bit tail.log2 then a &&& (bit w ||| D) else a &&& bit w
     else a).testBit b = true ↔
    a.testBit b = true ∧ (if D != 0 && tail != 0 then
      (without F (if tail != 0 && tail ^^^ bit tail.log2 != 0 then bit w else bit w ||| D),
        bit w ||| D) else (0,0)).1.testBit b = false := by
  by_cases h : D != 0 && tail != 0
  · rw [Bool.and_eq_true] at h
    simp only [h.1,h.2,ite_true,Bool.true_and]
    by_cases one : tail = bit tail.log2
    · have eq := (xor_zero _ _).mpr one
      rw [ite_eq_left (beq_iff_eq.mpr one),eq]
      simp [without_test,hit,Nat.testBit_and]
      grind
    · have ne : tail ^^^ bit tail.log2 ≠ 0 := mt (xor_zero _ _).mp one
      simp [one,ne,without_test,hit,Nat.testBit_and]
  simp only [h,Bool.false_eq_true,ite_false,Nat.zero_testBit,and_true]

private theorem reduce_ok {F b : Nat} (hit : F.testBit b = true) (D w a : Nat) :
    (reduce D w a).testBit b = true ↔
      a.testBit b = true ∧ (fork F w D).1.testBit b = false := by
  simp only [reduce,stone_eq,fork,twoEmpty]
  exact reduce_general hit D w a (D ^^^ bit D.log2)

@[inline] private def step (q : Words.Mask) (F w a : Nat) : Nat :=
  if a == 0 then 0 else reduce (PackedForks.replies q F w) w a

private theorem step_ok {F b : Nat} (hit : F.testBit b = true)
    (t : Words.Hist) (w a : Nat) :
    (step t.rawH F w a).testBit b = true ↔
      a.testBit b = true ∧ (fork F w (destinations t.view F w)).1.testBit b = false := by
  rw [step,PackedForks.replies_eq]
  by_cases z : a = 0
  · simp [z]
  simp only [beq_iff_eq,z,ite_false,reduce_ok hit]

def remaining (t : Words.Hist) (F : Nat) : Nat :=
  Bundle.fold (PackedForks.repeatMask t.rawH &&& F) (step t.rawH F) F

private theorem select {B W b w : Nat} {t : Words.Hist} (gt : t.view.Good W B) :
    ((PackedForks.repeatMask t.rawH &&& free B W).testBit w = true →
      (fork (free B W) w (destinations t.view (free B W) w)).1.testBit b = false) ↔
    ((Seg.Spoilers.candidates t.view (free B W)).testBit w = true →
      (fork (free B W) w (destinations t.view (free B W) w)).1.testBit b = false) := by
  by_cases occupied : (free B W).testBit w = true
  · by_cases two : twoEmpty (destinations t.view (free B W) w) = true
    · obtain ⟨orig,fast⟩ := PackedForks.detected gt (free_iff.mp occupied) two
      simp [orig,fast,occupied,Nat.testBit_and]
    · simp [fork,two]
  · simp [Seg.Spoilers.candidates,Nat.testBit_and,occupied]

theorem remaining_ok {B W b : Nat} {t : Words.Hist} (gt : t.view.Good W B)
    (hit : (free B W).testBit b = true) :
    (remaining t (free B W)).testBit b = true ↔
    (collectForks t.view (free B W)).1.testBit b = false := by
  let F := free B W
  have a := Bundle.fold_iff
    (P := fun m : Nat => m.testBit b = true)
    (Q := fun w => (fork F w (destinations t.view F w)).1.testBit b = false)
    (step := step t.rawH F) (step_ok hit t) (PackedForks.repeatMask t.rawH &&& F) F
  have d := Bundle.fold_iff
    (P := fun p : Nat × Nat => p.1.testBit b = false)
    (Q := fun w => (fork F w (destinations t.view F w)).1.testBit b = false)
    (step := addFork t.view F)
    (fun _ _ => by simp [addFork,Nat.testBit_or]) (Seg.Spoilers.candidates t.view F) (0,0)
  rw [remaining,collectForks,a,d]
  simp only [F,hit,Nat.zero_testBit,true_and]
  exact forall_congr' fun _ => forall_congr' fun _ => select gt

def explicitMask (s t : Words.Hist) (B W : Nat) (m : Boundaries) : Nat :=
  let F := free B W
  let high := (cut s.rawH m.unopposed).project
  F &&& (high ||| remaining t F)

theorem explicit_eq {B W : Nat} {t : Words.Hist} (gt : t.view.Good W B)
    (s : Words.Hist) (m : Boundaries) :
    explicitMask s t B W m = (Seg.Filters.spoilers s.view t.view B W 0 m.view).1 := by
  simp only [explicitMask,cut_eq,Words.Mask.project_eq,Words.Mask.block_view,
    Seg.Filters.spoilers,Seg.Filters.project,Repeated.eq gt]
  apply Nat.eq_of_testBit_eq
  intro b
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_and,Nat.testBit_or,without_test,Bool.and_eq_true,Bool.or_eq_true]
  apply and_congr_right
  intro hit
  rw [remaining_ok gt hit]
  change _ ∨ _ ↔ (!(_ && !((Bundle.project (s.rawH.view &&& m.unopposed.view)).testBit b))) = true
  simp only [Bool.not_eq_true',Bool.and_eq_false_iff,Bool.not_eq_false']
  exact or_comm

def spoilers (s t : Words.Hist) (B W r : Nat) (m : Boundaries) : Nat × Bundle :=
  if r == 0 then (explicitMask s t B W m,.empty) else PackedForks.spoilers s t B W r m

theorem spoilers_eq {B W : Nat} {t : Words.Hist} (gt : t.view.Good W B)
    (s : Words.Hist) (r : Nat) (m : Boundaries) :
    spoilers s t B W r m = Seg.Filters.spoilers s.view t.view B W r m.view := by
  unfold spoilers
  split
  · rename_i z
    rw [beq_iff_eq] at z
    subst r
    exact Prod.ext (explicit_eq gt s m) rfl
  exact PackedForks.spoilers_eq gt _ _ _

end Renju.Lower.WordsDirect.Unanswered
