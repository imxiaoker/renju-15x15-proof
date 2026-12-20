import Lower.Spoilers

/-! A reduced candidate set for the 252 marker. Any genuine double must use
at least two different three-stone White intervals through the same move.
Compute a mask of repeated cells before constructing the exit sets. -/
namespace Renju.Lower.Seg.Spoilers.Repeated

private def sweep : Nat → Nat → Nat → Nat → Nat
  | 0, q, _, more => if q == 0 then more else boardMask
  | n+1, q, seen, more =>
    if q == 0 then more else
    let i := q.log2
    let C := (line i).cells
    sweep n (q ^^^ bit i) (seen ||| C) (more ||| (seen &&& C))

def mask (q : Nat) := sweep 900 q 0 0

private def Hit (q b i : Nat) : Prop := q.testBit i = true ∧ (line i).cells.testBit b = true

private theorem detect {q b seen more : Nat} (hb : b < 225)
    (h : more.testBit b = true ∨
      (seen.testBit b = true ∧ ∃ i, Hit q b i) ∨
      (∃ i j, i ≠ j ∧ Hit q b i ∧ Hit q b j)) (n : Nat) :
    (sweep n q seen more).testBit b = true := by
  induction n generalizing q seen more with
  | zero =>
    rw [sweep]
    split
    · rename_i z
      rw [beq_iff_eq] at z
      simpa [Hit,z] using h
    · simp only [boardMask,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,hb]
  | succ n ih =>
    rw [sweep]
    split
    · rename_i z
      rw [beq_iff_eq] at z
      simpa [Hit,z] using h
    apply ih
    have rest {i : Nat} (m : Hit q b i) (ne : q.log2 ≠ i) : Hit (q ^^^ bit q.log2) b i :=
      ⟨by simp [Nat.testBit_xor,ne,m.1],m.2⟩
    rcases h with h|⟨old,i,hi⟩|⟨i,j,ne,hi,hj⟩
    · exact Or.inl (by simp [Nat.testBit_or,h])
    · by_cases e : q.log2 = i
      · subst i; exact Or.inl (by simp [Nat.testBit_or,Nat.testBit_and,old,hi.2])
      exact Or.inr (Or.inl ⟨by simp [Nat.testBit_or,old],_,rest hi e⟩)
    · by_cases e : q.log2 = i
      · subst i; exact Or.inr (Or.inl ⟨by simp [Nat.testBit_or,hi.2],_,rest hj ne⟩)
      by_cases f : q.log2 = j
      · subst j; exact Or.inr (Or.inl ⟨by simp [Nat.testBit_or,hj.2],_,rest hi e⟩)
      exact Or.inr (Or.inr ⟨i,j,ne,rest hi e,rest hj f⟩)

private theorem pair_of_two {m : Nat} (h : twoEmpty m = true) :
    ∃ u v, m.testBit u = true ∧ m.testBit v = true ∧ u ≠ v := by
  simp only [twoEmpty,Bool.and_eq_true,bne_iff_ne] at h
  have x := Nat.testBit_log2 h.1
  have y := Nat.testBit_log2 h.2
  have ne : m.log2 ≠ (m ^^^ bit m.log2).log2 := by
    intro eq
    rw [← eq] at y
    simp [Nat.testBit_xor,x] at y
  exact ⟨_,_,x,by simpa [Nat.testBit_xor, ne] using y,ne⟩

private theorem line_of_dest {B W w u : Nat} {t : Hist}
    (vw : Vacant B W w) (hu : (destinations t (free B W) w).testBit u = true) :
    ∃ i, i < 900 ∧ Hit t.h w i ∧ (line i).cells.testBit u = true ∧
      (W ||| bit w).testBit u = false := by
  simp only [destinations,without_test,Nat.testBit_and,Bool.and_eq_true,
    Bool.not_eq_true',bit_test,decide_eq_false_iff_not] at hu
  obtain ⟨⟨project,freeU⟩,ne⟩ := hu
  obtain ⟨i,hi,mem,hit⟩ := Bundle.project_iff.mp project
  rw [Bundle.windows_eq] at hit
  rw [Nat.testBit_and,Bool.and_eq_true,touched_bit hi vw.1] at mem
  exact ⟨i,hi,mem,hit,by simp [Nat.testBit_or,(free_iff.mp freeU).2.2,ne]⟩

private theorem atMostFive (B i : Nat) : weight B i ≤ 5 := by
  unfold weight stones
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  simp [segment]

theorem repeated {B W w : Nat} {t : Hist} (gt : t.Good W B) (vw : Vacant B W w)
    (two : twoEmpty (destinations t (free B W) w) = true) :
    (candidates t (free B W)).testBit w = true ∧ (mask t.h).testBit w = true := by
  obtain ⟨u,v,hu,hv,ne⟩ := pair_of_two two
  obtain ⟨i,hi,wi,ui,emptyU⟩ := line_of_dest vw hu
  obtain ⟨j,hj,wj,vj,emptyV⟩ := line_of_dest vw hv
  have diff : i ≠ j := by
    intro eq
    subst j
    have last : (W ||| bit w ||| bit u).testBit v = false := by
      simp [Nat.testBit_or,emptyV,ne]
    have n := (gt i hi 3 (by decide)).mp wi.1
    have m := atMostFive (W ||| bit w ||| bit u ||| bit v) i
    rw [grow hi last,grow hi emptyU,grow hi vw.2.2,ite_eq_left wi.2,ite_eq_left ui,
      ite_eq_left vj,n.2.2] at m
    omega
  refine ⟨?_,detect vw.1 (Or.inr (Or.inr ⟨i,j,diff,wi,wj⟩)) 900⟩
  rw [candidates,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨Bundle.project_hit hi wi.1 wi.2,free_iff.mpr vw⟩


def fast (t : Hist) (F : Nat) : Nat × Nat :=
  Bundle.fold (mask t.h &&& F) (addFork t F) (0,0)

private def read (k : Bool) (p : Nat × Nat) := if k then p.1 else p.2

private theorem inputs {B W w : Nat} {t : Hist} (gt : t.Good W B)
    {P : Nat × Nat → Prop} (base : P (0,0)) :
    ((mask t.h &&& free B W).testBit w = true →
      P (fork (free B W) w (destinations t (free B W) w))) ↔
    ((candidates t (free B W)).testBit w = true →
      P (fork (free B W) w (destinations t (free B W) w))) := by
  by_cases occupied : (free B W).testBit w = true
  · by_cases two : twoEmpty (destinations t (free B W) w) = true
    · obtain ⟨orig,quicker⟩ := repeated gt (free_iff.mp occupied) two
      simp [orig,quicker,occupied,Nat.testBit_and]
    · simp [fork,two,base]
  · simp [candidates,Nat.testBit_and,occupied]

private theorem matched {B W : Nat} {t : Hist} (gt : t.Good W B) (k : Bool) (x : Nat) :
    (read k (fast t (free B W))).testBit x = false ↔
    (read k (collectForks t (free B W))).testBit x = false := by
  let F := free B W
  have eval (m : Nat) := Bundle.fold_iff
    (P := fun p : Nat × Nat => (read k p).testBit x = false)
    (Q := fun w => (read k (fork F w (destinations t F w))).testBit x = false)
    (step := addFork t F)
    (fun i p => by cases k <;> simp [addFork,read,Nat.testBit_or]) m (0,0)
  unfold fast collectForks
  rw [eval,eval]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro w
  apply forall_congr'
  intro _
  exact inputs (w := w) gt (P := fun p => (read k p).testBit x = false)
    (by cases k <;> simp [read])

theorem eq {B W : Nat} {t : Hist} (gt : t.Good W B) :
    fast t (free B W) = collectForks t (free B W) := by
  have equal (k : Bool) : read k (fast t (free B W)) = read k (collectForks t (free B W)) := by
    apply Nat.eq_of_testBit_eq
    intro x
    apply Bool.eq_iff_iff.mpr
    rw [← Bool.not_eq_false, ← Bool.not_eq_false, matched gt]
  exact Prod.ext (equal true) (equal false)

end Renju.Lower.Seg.Spoilers.Repeated

namespace Renju.Lower.Seg

/-- Only the computation of the White fork masks differs from spoilers.
All guard components and the explicit Black replies are unchanged. -/
def fastSpoilers (s t : Hist) (B W r : Nat) : Nat × Bundle :=
  let F := free B W
  let forks := Spoilers.Repeated.fast t F
  (without F (without forks.1 (reserveWins s B)),Spoilers.guard s B r forks.2)

theorem fastSpoilers_eq {s t : Hist} {B W r : Nat} (gt : t.Good W B) :
    fastSpoilers s t B W r = spoilers s t B W r := by
  simp only [fastSpoilers,spoilers,Spoilers.Repeated.eq gt]

theorem fastSpoilers_sound {s t : Hist} {B W k r : Nat}
    (gs : s.Good B W) (gt : t.Good W B)
    (width : Width B W (k+1) r) (hk : 1 ≤ k) (now : immediate s B = true) :
    ∀ b, Vacant B W b → (fastSpoilers s t B W r).1.testBit b = false →
      Explicit k B W r b (fastSpoilers s t B W r).2.toGuard := by
  rw [fastSpoilers_eq gt]
  exact spoilers_sound gs gt width hk now

end Renju.Lower.Seg
