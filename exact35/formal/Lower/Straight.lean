import Lower.StraightFour

/-! The only way to threaten two distinct exact fives after a legal Black
move, provided there was no previous win, is to complete the four interior
stones of an open six-cell interval. -/
namespace Renju.Lower.Straight
open Geometry Windows FoulSpec

def OpenSix (B W : Nat) (a : Direction) (p : Nat) : Prop :=
  (∀ j : Fin 6, Inside a p j.val ∧ W.testBit (index a p j.val) = false) ∧
  B.testBit p = false ∧ B.testBit (index a p 5) = false ∧
  ¬ Occupied B a p (-1) ∧ ¬ Occupied B a p 6

def Fills (B b : Nat) (a : Direction) (p : Nat) : Prop :=
  (∃ j : Fin 5, 0 < j.val ∧ index a p j.val = b) ∧
  (∀ j : Fin 5, 0 < j.val → (B ||| bit b).testBit (index a p j.val) = true)

private theorem gap_last {S y p q : Nat} {a : Direction}
    (eq : support S a p = support S a q)
    (ey : Five (S ||| bit y) y a q) (order : p < q)
    :
    index a q 4 = y := by
  apply Classical.byContradiction
  intro ne
  have u := filled ey (show cell a q (index a q 4) from ⟨4,rfl⟩) ne
  have h : support S a q (index a q 4) := ⟨⟨4,rfl⟩,u⟩
  rw [← eq] at h
  obtain ⟨j,hj⟩ := h.1
  rw [number,show index a q 4 = 4*stride a + q from number a q 4] at hj
  have le := Nat.mul_le_mul_right (stride a) (show j.val ≤ 4 by omega)
  omega

private theorem no_white {S W x p : Nat} {a : Direction}
    (sep : W &&& S = 0) (v : Vacant S W x) (e : Five (S ||| bit x) x a p)
    (j : Fin 5) : W.testBit (index a p j.val) = false := by
  have d := congrArg (fun n : Nat => n.testBit (index a p j.val)) (white_add sep v.2.2)
  simpa [Nat.testBit_and,(e.1 j).2] using d

private theorem lift_edge {B b x p : Nat} {a : Direction} {k : Int}
    (e : ¬ Occupied (B ||| bit b ||| bit x) a p k) : ¬ Occupied B a p k := by
  intro h
  exact e ⟨h.1,by simp [Nat.testBit_or,h.2]⟩

private theorem before {B W b x y p q : Nat} {a : Direction}
    (sep : W &&& (B ||| bit b) = 0)
    (vx : Vacant (B ||| bit b) W x) (vy : Vacant (B ||| bit b) W y)
    (ex : Exact (B ||| bit b ||| bit x) x a p)
    (ey : Exact (B ||| bit b ||| bit y) y a q)
    (inc : cell a p b)
    (eq : support (B ||| bit b) a p = support (B ||| bit b) a q)
    (order : p < q) :
    OpenSix B W a p ∧ Fills B b a p ∧ p = x ∧ index a p 5 = y := by
  obtain ⟨xp,hq⟩ := start_gap eq ex.1 order
  have yq := gap_last eq ey.1 order
  have eq1 : index a p 1 = q := by simpa [hq] using number a p 1
  have shift (k : Int) := rebase (a := a) (p := p) (j := 1) (ex.1.1 1).1 eq1 k
  have end5 : index a p 5 = y := (shift 5).2.symm.trans yq
  have fx := vx.2.1
  have fy := vy.2.1
  rw [Nat.testBit_or,Bool.or_eq_false_iff] at fx fy
  refine ⟨⟨?_, xp ▸ ?_, ?_, lift_edge ex.2.1, ?_⟩,⟨?_,?_⟩,xp,end5⟩
  · intro j
    by_cases h : j.val < 5
    · exact ⟨(ex.1.1 ⟨j.val,h⟩).1,no_white sep vx ex.1 ⟨j.val,h⟩⟩
    have hj : j.val = 5 := by omega
    rw [hj]
    exact ⟨(shift 5).1.mp (ey.1.1 4).1, by rw [show index a p (↑(5:Nat)) = y from end5]; exact vy.2.2⟩
  · exact fx.1
  · rw [end5]; exact fy.1
  · intro last
    exact lift_edge ey.2.2 ⟨(shift 6).1.mpr last.1, by
      rw [show index a q 5 = index a p 6 from (shift 6).2]
      exact last.2⟩
  · obtain ⟨j,jb⟩ := inc
    refine ⟨j,?_,jb⟩
    have bx : b ≠ x := by simpa using fx.2
    rw [number] at jb
    by_cases h : j.val = 0
    · simp [h] at jb
      exact False.elim (bx (jb.symm.trans xp))
    · omega
  · intro j pos
    have nn : index a p j.val ≠ x := by
      rw [number]
      have hp := Nat.mul_pos pos (stride_pos a)
      omega
    exact filled ex.1 ⟨j,rfl⟩ nn


/-- Two different legal winning exits force one open straight four.
The endpoints of that six-cell interval are exactly the winning squares. -/
theorem two_wins {B W b x y : Nat} (bound : B < 2^225) (sep : W &&& B = 0)
    (now : clear B W = true) (vb : Vacant B W b) (legal : foul (B ||| bit b) W b = false)
    (vx : Vacant (B ||| bit b) W x) (vy : Vacant (B ||| bit b) W y)
    (wx : (wins (B ||| bit b)).testBit x = true)
    (wy : (wins (B ||| bit b)).testBit y = true) (ne : x ≠ y) :
    ∃ a p, OpenSix B W a p ∧ Fills B b a p ∧
      ((p = x ∧ index a p 5 = y) ∨ (p = y ∧ index a p 5 = x)) := by
  obtain ⟨_,a,p,ex⟩ := (wins_iff _ _).mp wx
  obtain ⟨_,c,q,ey⟩ := (wins_iff _ _).mp wy
  have eq := same_support bound sep now vb legal vx vy ex ey
  have ac := same_axis eq ex.1
  subst c
  have d := white_add sep vb.2.2
  rcases Nat.lt_trichotomy p q with lt|same|gt
  · obtain ⟨o,f,t⟩ := before d vx vy ex ey (gap_in_line now vx ex) eq lt
    exact ⟨a,p,o,f,Or.inl t⟩
  · subst q
    have h := filled ex.1 (show cell a p y from ey.1.2) (Ne.symm ne)
    exact False.elim (Bool.false_ne_true (vy.2.1.symm.trans h))
  · obtain ⟨o,f,t⟩ := before d vy vx ey ex (gap_in_line now vy ey) eq.symm gt
    exact ⟨a,q,o,f,Or.inr t⟩

/-- One unoccupied White reply is enough if any winning continuations
coincide. If there is none, pick any spare square. -/
theorem block {S W : Nat}
    (space : ∃ w, Vacant S W w)
    (unique : ∀ x y, Vacant S W x → Vacant S W y →
      (wins S).testBit x = true → (wins S).testBit y = true → x = y) :
    ∃ w, Vacant S W w ∧ Holds 1 S (W ||| bit w) := by
  have choose : ∃ w, Vacant S W w ∧
      ∀ y, Vacant S W y → (wins S).testBit y = true → w = y := by
    by_cases ex : ∃ w, Vacant S W w ∧ (wins S).testBit w = true
    · obtain ⟨w,vw,win⟩ := ex
      exact ⟨w,vw,fun y vy h => unique w y vw vy win h⟩
    obtain ⟨w,vw⟩ := space
    exact ⟨w,vw,fun y vy h => False.elim (ex ⟨y,vy,h⟩)⟩
  obtain ⟨w,vw,ok⟩ := choose
  refine ⟨w,vw,?_⟩
  rw [Holds]
  intro y vy
  refine ⟨Bool.eq_false_iff.mpr ?_, fun _ => Or.inl rfl⟩
  intro hy
  have freeY := vy.2.2
  rw [Nat.testBit_or,Bool.or_eq_false_iff] at freeY
  have ey := ok y ⟨vy.1,vy.2.1,freeY.1⟩ hy
  simpa [ey] using freeY.2

/-- The restriction can also be used for a single Black move, e.g. the
forced block of White's unique winning move in a terminal branch. -/
theorem safeAt {B W b : Nat} (bound : B < 2^225) (sep : W &&& B = 0)
    (now : clear B W = true) (space : twoEmpty (free B W) = true)
    (vb : Vacant B W b) (legal : foul (B ||| bit b) W b = false)
    (closed : ∀ a p, OpenSix B W a p → ¬ Fills B b a p) :
    ∃ w, Vacant (B ||| bit b) W w ∧ Holds 1 (B ||| bit b) (W ||| bit w) := by
  apply block (otherEmpty space b)
  intro x y vx vy wx wy
  apply Classical.byContradiction
  intro ne
  obtain ⟨a,p,o,f,_⟩ := two_wins bound sep now vb legal vx vy wx wy ne
  exact closed a p o f

theorem safe {B W : Nat} (bound : B < 2^225) (sep : W &&& B = 0)
    (now : clear B W = true) (space : twoEmpty (free B W) = true)
    (closed : ∀ a p, OpenSix B W a p → ∀ b, Vacant B W b → ¬ Fills B b a p) :
    Holds 2 B W := by
  rw [Holds]
  intro b vb
  refine ⟨noWin now b vb,fun legal => Or.inr ?_⟩
  obtain ⟨w,vw,hold⟩ := safeAt bound sep now space vb legal
    (fun a p o => closed a p o b vb)
  exact ⟨w,vw,Or.inr hold⟩

end Renju.Lower.Straight
