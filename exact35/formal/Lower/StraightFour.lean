import Lower.Windows

/-! A legal move that sets up two immediate wins must use the same four
stones for both completions. Convert each witness to the coordinate rule. -/
namespace Renju.Lower.Straight
open Geometry FoulSpec Windows

/-- Move the origin along a line, preserving off-board offsets as well. -/
theorem rebase {a : Direction} {p q : Nat} {j : Int}
    (inside : Inside a p j) (eq : index a p j = q) (k : Int) :
    (Inside a q (k-j) ↔ Inside a p k) ∧ index a q (k-j) = index a p k := by
  have c : ↑(q % 15) = col a p j := by
    unfold index at eq
    unfold Inside at inside
    omega
  have r : ↑(q / 15) = row a p j := by
    unfold index at eq
    unfold Inside at inside
    omega
  have x : col a q (k-j) = col a p k := by
    change Int.ofNat (q % 15) = col a p j at c
    unfold col at c ⊢
    rw [c, Int.sub_mul]
    omega
  have y : row a q (k-j) = row a p k := by
    change Int.ofNat (q / 15) = row a p j at r
    unfold row at r ⊢
    rw [r, Int.sub_mul]
    omega
  simp [Inside, index, x, y]

def cell (a : Direction) (p i : Nat) : Prop :=
  ∃ j : Fin 5, index a p j.val = i

def support (S : Nat) (a : Direction) (p : Nat) : Cells :=
  fun i => cell a p i ∧ stones S i

theorem occupied_of_cell {S x p i : Nat} {a : Direction} (e : Five S x a p)
    (u : cell a p i) : stones S i := by
  obtain ⟨j,rfl⟩ := u
  exact (e.1 j).2

theorem filled {S x p i : Nat} {a : Direction} (e : Five (S ||| bit x) x a p)
    (u : cell a p i) (ne : i ≠ x) : stones S i := by
  have h := occupied_of_cell e u
  simpa [stones,Nat.testBit_or, Ne.symm ne] using h

theorem gap_in_line {B W b x p : Nat} {a : Direction}
    (now : clear B W = true) (v : Vacant (B ||| bit b) W x)
    (e : Exact (B ||| bit b ||| bit x) x a p) : cell a p b := by
  apply Classical.byContradiction
  intro out
  have lift {i : Int} (h : Occupied (B ||| bit x) a p i) :
      Occupied (B ||| bit b ||| bit x) a p i := by
    refine ⟨h.1,?_⟩
    have t := h.2
    simp only [Nat.testBit_or,Bool.or_eq_true] at t ⊢
    grind only
  have old : Exact (B ||| bit x) x a p := by
    refine ⟨⟨?_,e.1.2⟩, fun before => e.2.1 (lift before), fun after => e.2.2 (lift after)⟩
    intro j
    have ne : b ≠ index a p j.val := fun h => out ⟨j,h.symm⟩
    exact ⟨(e.1.1 j).1, by simpa [Nat.testBit_or,ne] using (e.1.1 j).2⟩
  have empty := v.2.1
  rw [Nat.testBit_or,Bool.or_eq_false_iff] at empty
  have fail := noWin now x ⟨v.1,empty.1,v.2.2⟩
  have win := (wins_iff _ _).mpr ⟨empty.1,a,p,old⟩
  exact Bool.false_ne_true (fail.symm.trans win)

private theorem core_iff {S x p b : Nat} {a : Direction}
    (e : Five S x a p) (j : Fin 5) (eq : index a p j.val = b) (i : Nat) :
    five (point b a j.val) i ↔ cell a p i := by
  have atK (k : Fin 5) : point b a j.val k.val i ↔ index a p k.val = i := by
    have t := rebase (e.1 j).1 eq k.val
    simp [point,t.1,t.2,(e.1 k).1]
  constructor
  · rintro (h|h|h|h|h)
    · exact ⟨0,(atK 0).mp h⟩
    · exact ⟨1,(atK 1).mp h⟩
    · exact ⟨2,(atK 2).mp h⟩
    · exact ⟨3,(atK 3).mp h⟩
    · exact ⟨4,(atK 4).mp h⟩
  · rintro ⟨k,h⟩
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    have v := (atK k).mpr h
    rcases hk with rfl|rfl|rfl|rfl|rfl
    · exact Or.inl v
    · exact Or.inr (Or.inl v)
    · exact Or.inr (Or.inr (Or.inl v))
    · exact Or.inr (Or.inr (Or.inr (Or.inl v)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr v)))

theorem four {S W b x p : Nat} {a : Direction} (sep : W &&& S = 0)
    (v : Vacant S W x) (inc : cell a p b)
    (e : Exact (S ||| bit x) x a p) :
    Formation S W (FiveTarget b) (fun _ => True) (support S a p) := by
  obtain ⟨j,eq⟩ := inc
  have toCell := core_iff e.1 j eq
  have shift := rebase (e.1.1 j).1 eq
  have edge (k : Int) (t : ¬ Occupied (S ||| bit x) a p k) {i : Nat}
      (m : point b a j.val k i) : ¬ stones S i := by
    have hi := (shift k).1.mp m.1
    have eqi := (shift k).2.symm.trans m.2
    intro occ
    exact t ⟨hi,by simp [eqi,Nat.testBit_or,show S.testBit i = true from occ]⟩
  refine ⟨toFive (point b a j.val),x,⟨a,j.val,j.isLt, (shift 0).1.mpr (e.1.1 0).1,
    (shift 4).1.mpr (e.1.1 4).1,rfl⟩,?_,trivial⟩
  unfold FoulSpec.Fits
  simp only [toFive,toCell]
  refine ⟨?_,?_,?_,rfl⟩
  · intro i
    constructor
    · rintro ⟨ci,n⟩
      exact Classical.byContradiction fun ne => n (filled e.1 ci ne)
    · rintro rfl
      exact ⟨e.1.2,by simp [stones,v.2.1]⟩
  · rintro i (h|h)
    · exact edge (-1) e.2.1 h
    · exact edge 5 e.2.2 h
  · intro i ci
    have d := congrArg (fun n : Nat => n.testBit i) (white_add sep v.2.2)
    have si := occupied_of_cell e.1 ci
    simp only [stones] at si ⊢
    simp [Nat.testBit_and,si] at d
    simp [d]


theorem same_support {B W b x y p q : Nat} {a c : Direction}
    (bound : B < 2^225) (sep : W &&& B = 0) (now : clear B W = true)
    (vb : Vacant B W b) (legal : foul (B ||| bit b) W b = false)
    (vx : Vacant (B ||| bit b) W x) (vy : Vacant (B ||| bit b) W y)
    (ex : Exact (B ||| bit b ||| bit x) x a p)
    (ey : Exact (B ||| bit b ||| bit y) y c q) :
    support (B ||| bit b) a p = support (B ||| bit b) c q := by
  apply Classical.byContradiction
  intro different
  have n : ¬ Win (B ||| bit b) b := by
    intro w
    have bad := (wins_iff B b).mpr ⟨vb.2.1,w⟩
    exact Bool.false_ne_true ((noWin now b vb).symm.trans bad)
  have d := white_add sep vb.2.2
  have f : Foul (B ||| bit b) W b := by
    rw [Foul]
    exact ⟨n,Or.inr (Or.inl ⟨_,_,different,four d vx (gap_in_line now vx ex) ex,
      four d vy (gap_in_line now vy ey) ey⟩)⟩
  have upper : B ||| bit b < 2^225 := by
    apply Nat.or_lt_two_pow bound
    simp only [bit,Nat.shiftLeft_eq,Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) vb.1
  exact (legal_iff _ _ _ upper vb.1).mp legal f

/-- Different directions meet in at most one square on any two length-five
segments. The four possible positive differences are 1, 14, 15 and 16. -/
private theorem parallel {a c : Direction} {p q u v : Nat}
    (hne : u ≠ v) (au : cell a p u) (av : cell a p v)
    (cu : cell c q u) (cv : cell c q v) : a = c := by
  obtain ⟨i,hi⟩ := au
  obtain ⟨j,hj⟩ := av
  obtain ⟨k,hk⟩ := cu
  obtain ⟨l,hl⟩ := cv
  simp only [number] at hi hj hk hl
  cases a <;> cases c <;> first | rfl | (simp [stride,Direction.dx,Direction.dy] at hi hj hk hl; omega)

theorem stride_pos (a : Direction) : 0 < stride a := by cases a <;> decide

private theorem first (a : Direction) (p : Nat) : cell a p p :=
  ⟨0,by simpa using number a p 0⟩

private theorem second (a : Direction) (p : Nat) : cell a p (stride a+p) :=
  ⟨1,by simpa using number a p 1⟩

private theorem third (a : Direction) (p : Nat) : cell a p (2*stride a+p) :=
  ⟨2,number a p 2⟩

private theorem transfer {a c : Direction} {S x p q i : Nat}
    (eq : support S a p = support S c q)
    (e : Five (S ||| bit x) x a p) (ci : cell a p i) (ne : i ≠ x) : cell c q i := by
  have h : support S a p i := ⟨ci,filled e ci ne⟩
  rw [eq] at h
  exact h.1

theorem same_axis {a c : Direction} {S x p q : Nat}
    (eq : support S a p = support S c q)
    (e : Five (S ||| bit x) x a p) : a = c := by
  have u := transfer eq e (first a p)
  have v := transfer eq e (second a p)
  have w := transfer eq e (third a p)
  have hp := stride_pos a
  by_cases m : p = x
  · exact parallel (by omega) (second a p) (third a p) (v (by omega)) (w (by omega))
  by_cases n : stride a + p = x
  · exact parallel (by omega) (first a p) (third a p) (u m) (w (by omega))
  exact parallel (by omega) (first a p) (second a p) (u m) (v n)

theorem start_gap {a : Direction} {S x p q : Nat}
    (eq : support S a p = support S a q)
    (e : Five (S ||| bit x) x a p) (order : p < q) : p = x ∧ q = stride a + p := by
  have xp : p = x := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨j,hj⟩ := transfer eq e (first a p) ne
    rw [number] at hj
    omega
  have hp := stride_pos a
  obtain ⟨j,hj⟩ := transfer eq e (second a p) (by omega)
  rw [number] at hj
  by_cases hz : j.val = 0
  · simp [hz] at hj
    exact ⟨xp,hj⟩
  have pos : stride a ≤ j.val * stride a := by
    simpa using Nat.mul_le_mul_right (stride a) (show 1 ≤ j.val by omega)
  omega

end Renju.Lower.Straight
