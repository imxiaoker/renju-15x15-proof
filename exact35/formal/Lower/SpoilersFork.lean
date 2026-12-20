import Lower.BundleExtra
import Lower.Histogram

/-!
Marker 252 groups moves for which White can create two winning exits.
The destinations of a White move are the other gaps in its unobstructed
three-stone windows. They form a set, so overlapping windows never
contribute the same winning exit twice.
-/
namespace Renju.Lower.Seg.Spoilers

/-- Candidate White moves and the winning points left after one of them. -/
@[inline] def candidates (t : Hist) (F : Nat) : Nat := Bundle.project t.h &&& F

@[inline] def destinations (t : Hist) (F w : Nat) : Nat :=
  without (Bundle.project (t.h &&& touched w) &&& F) (bit w)

/-- A Black stone can remove at most one exit. With exactly two exits
it must miss both, with three or more it need only miss the fork move. -/
@[inline] def fork (F w D : Nat) : Nat × Nat :=
  if twoEmpty D then
    let used := bit w ||| D
    let blocked := if twoEmpty (D ^^^ bit D.log2) then bit w else used
    (without F blocked,used)
  else (0,0)

@[inline] def addFork (t : Hist) (F w : Nat) (acc : Nat × Nat) : Nat × Nat :=
  let pair := fork F w (destinations t F w)
  (acc.1 ||| pair.1,acc.2 ||| pair.2)

/-- The first component records moves answered by some fork. The second
protects the move and every possible destination against hidden stones. -/
def collectForks (t : Hist) (F : Nat) : Nat × Nat :=
  Bundle.fold (candidates t F) (addFork t F) (0,0)

theorem find_fork {t : Hist} {F b : Nat}
    (h : (collectForks t F).1.testBit b = true) :
    ∃ w, w < 900 ∧ (candidates t F).testBit w = true ∧
      (fork F w (destinations t F w)).1.testBit b = true := by
  have step := Bundle.fold_iff
    (P := fun a : Nat × Nat => a.1.testBit b = false)
    (Q := fun w => (fork F w (destinations t F w)).1.testBit b = false)
    (step := addFork t F)
    (fun _ _ => by simp only [addFork,Nat.testBit_or,Bool.or_eq_false_iff])
    (candidates t F) (0,0)
  rw [← Bool.not_eq_false,collectForks,step] at h
  simpa using h

theorem protected_fork {t : Hist} {F x w : Nat}
    (av : (collectForks t F).2.testBit x = false)
    (hw : w < 900) (candidate : (candidates t F).testBit w = true) :
    (fork F w (destinations t F w)).2.testBit x = false := by
  have step := Bundle.fold_iff
    (P := fun a : Nat × Nat => a.2.testBit x = false)
    (Q := fun w => (fork F w (destinations t F w)).2.testBit x = false)
    (step := addFork t F)
    (fun _ _ => by simp only [addFork,Nat.testBit_or,Bool.or_eq_false_iff])
    (candidates t F) (0,0)
  exact (step.mp av).2 w hw candidate

private theorem tail {D x : Nat} (nz : D ≠ 0)
    (h : (D ^^^ bit D.log2).testBit x = true) : D.testBit x = true ∧ D.log2 ≠ x := by
  by_cases e : D.log2 = x
  · subst x
    simp [Nat.testBit_xor,Nat.testBit_log2 nz] at h
  · exact ⟨by simpa [Nat.testBit_xor,e] using h,e⟩

private theorem pair {D : Nat} (h : twoEmpty D = true) :
    ∃ u v, D.testBit u = true ∧ D.testBit v = true ∧ u ≠ v := by
  simp only [twoEmpty,Bool.and_eq_true,bne_iff_ne] at h
  obtain ⟨other,ne⟩ := tail h.1 (Nat.testBit_log2 h.2)
  exact ⟨_,_,Nat.testBit_log2 h.1,other,ne⟩

private theorem three {D : Nat} (h : D ≠ 0)
    (many : twoEmpty (D ^^^ bit D.log2) = true) (b : Nat) :
    ∃ u v, D.testBit u = true ∧ D.testBit v = true ∧ u ≠ v ∧ b ≠ u ∧ b ≠ v := by
  obtain ⟨u,v,tu,tv,ne⟩ := pair many
  obtain ⟨hu,nu⟩ := tail h tu
  obtain ⟨hv,nv⟩ := tail h tv
  by_cases x : b = u
  · subst b
    exact ⟨_,_,Nat.testBit_log2 h,hv,nv,Ne.symm nu,ne⟩
  by_cases y : b = v
  · subst b
    exact ⟨_,_,Nat.testBit_log2 h,hu,nu,Ne.symm nv,x⟩
  exact ⟨_,_,hu,hv,ne,x,y⟩

theorem exits {F w D b : Nat} (h : (fork F w D).1.testBit b = true) :
    (fork F w D).2 = bit w ||| D ∧ b ≠ w ∧
      ∃ u v, D.testBit u = true ∧ D.testBit v = true ∧ u ≠ v ∧ b ≠ u ∧ b ≠ v := by
  unfold fork at h ⊢
  split at h
  · rename_i two
    rw [ite_eq_left two]
    refine ⟨rfl,?_⟩
    cases count : twoEmpty (D ^^^ bit D.log2) with
    | true =>
      simp only [count,ite_true,without_test,Bool.and_eq_true,Bool.not_eq_true',
        bit_test,decide_eq_false_iff_not] at h
      simp only [twoEmpty,Bool.and_eq_true,bne_iff_ne] at two
      have nz := two.1
      exact ⟨Ne.symm h.2,three nz count b⟩
    | false =>
      simp only [count,Bool.false_eq_true,ite_false,without_test,Bool.and_eq_true,
        Bool.not_eq_true',Nat.testBit_or,Bool.or_eq_false_iff,bit_test,
        decide_eq_false_iff_not] at h
      obtain ⟨u,v,hu,hv,ne⟩ := pair two
      have miss {i : Nat} (hi : D.testBit i = true) : b ≠ i :=
        fun e => Bool.false_ne_true (h.2.2.symm.trans (e.symm ▸ hi))
      exact ⟨Ne.symm h.2.1,u,v,hu,hv,ne,miss hu,miss hv⟩
  · simp at h

theorem available {t : Hist} {B W w : Nat}
    (h : (candidates t (free B W)).testBit w = true) : Vacant B W w := by
  rw [candidates,Nat.testBit_and,Bool.and_eq_true] at h
  exact free_iff.mp h.2

theorem window {t : Hist} {B W w u : Nat} (gt : t.Good W B)
    (vw : Vacant B W w)
    (h : (destinations t (free B W) w).testBit u = true) :
    Vacant B (W ||| bit w) u ∧
      ∃ i, i < 900 ∧ (line i).valid = true ∧ weight (W ||| bit w) i = 4 ∧
        (line i).cells.testBit u = true := by
  simp only [destinations,without_test,Nat.testBit_and,Bool.and_eq_true,
    Bool.not_eq_true',bit_test,decide_eq_false_iff_not] at h
  obtain ⟨⟨projection,empty⟩,ne⟩ := h
  have vu := free_iff.mp empty
  obtain ⟨i,hi,hit,mem⟩ := Bundle.project_iff.mp projection
  rw [Bundle.windows_eq] at mem
  rw [Nat.testBit_and,Bool.and_eq_true,touched_bit hi vw.1] at hit
  obtain ⟨valid,_,three⟩ := (gt i hi 3 (by decide)).mp hit.1
  exact ⟨⟨vu.1,vu.2.1,by simp [Nat.testBit_or,vu.2.2,ne]⟩,
    i,hi,valid,by rw [grow hi vw.2.2,ite_eq_left hit.2,three],mem⟩

end Renju.Lower.Seg.Spoilers
