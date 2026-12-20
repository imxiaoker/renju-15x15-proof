import Lower.Histogram

namespace Renju.Lower.Seg

def mass (B : Nat) := stones B (List.range 225)

theorem mass_add (B b : Nat) : mass (B ||| bit b) ≤ mass B + 1 := by
  apply Nat.le_trans (extra_stone List.nodup_range B b)
  unfold mass
  split <;> omega

theorem mass_hidden (B : Nat) (xs : List Nat) : mass (place B xs) ≤ mass B + xs.length := by
  induction xs with
  | nil => simp [place]
  | cons x xs ih =>
    rw [place,List.length_cons]
    have := mass_add (place B xs) x
    omega

theorem bound_add {B x : Nat} (h : B < 2^225) (v : x < 225) : B ||| bit x < 2^225 :=
  Nat.or_lt_two_pow h (by
    rw [bit,Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by decide) v)

theorem bound_hidden {B W : Nat} {xs : List Nat} (h : B < 2^225)
    (v : ∀ x ∈ xs, Vacant B W x) : place B xs < 2^225 := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    rw [List.forall_mem_cons] at v
    exact bound_add (ih v.2) v.1.1

theorem sum_cover {B W : Nat} (l : List Nat)
    (full : ∀ x ∈ l, B.testBit x = true ∨ W.testBit x = true) :
    l.length ≤ stones B l + stones W l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.forall_mem_cons] at full
    have t := ih full.2
    unfold stones at t ⊢
    cases e : B.testBit x <;> cases f : W.testBit x <;>
      simp [e,f] at full ⊢ <;> omega

theorem gap {B W : Nat} (h : mass B + mass W < 225) : ∃ t, Vacant B W t := by
  apply Classical.byContradiction
  intro empty
  have all : ∀ x ∈ List.range 225, B.testBit x = true ∨ W.testBit x = true := by
    intro x hx
    cases u : B.testBit x with
    | true => exact .inl rfl
    | false =>
      cases v : W.testBit x with
      | true => exact .inr rfl
      | false => exact False.elim (empty ⟨x,List.mem_range.mp hx,u,v⟩)
  have bad := sum_cover _ all
  rw [List.length_range] at bad
  exact Nat.not_le_of_gt h bad

theorem two_gaps {B W : Nat} (h : mass B + mass W + 2 ≤ 225) :
    twoEmpty (free B W) = true := by
  unfold twoEmpty
  rw [Bool.and_eq_true,bne_iff_ne,bne_iff_ne]
  constructor
  · obtain ⟨x,hx⟩ := gap (B := B) (W := W) (by omega)
    have e := free_iff.mpr hx
    intro z; rw [z] at e; simp at e
  · let b := (free B W).log2
    have := mass_add B b
    obtain ⟨x,hx⟩ := gap (B := B ||| bit b) (W := W) (by omega)
    have hx' := hx.2.1
    rw [Nat.testBit_or,Bool.or_eq_false_iff] at hx'
    have f := free_iff.mpr (show Vacant B W x from ⟨hx.1,hx'.1,hx.2.2⟩)
    intro z
    have test := congrArg (fun n : Nat => n.testBit x) z
    rw [Nat.testBit_xor,f,hx'.2] at test
    simp at test

structure Width (B W k r : Nat) : Prop where
  black : B < 2^225
  white : W < 2^225
  sep : W &&& B = 0
  openCells : mass B + mass W + 2*k + r ≤ 225

def ample (B W k : Nat) : Bool :=
  B < 2^225 && W < 2^225 && W &&& B == 0 && mass B + mass W + 2*k ≤ 225

theorem ample_ok {B W k : Nat} (h : ample B W k = true) : Width B W k 0 := by
  simp only [ample,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem Width.step {B W k r b w : Nat} (s : Width B W (k+1) r)
    (v : Vacant B W b) (t : Vacant (B ||| bit b) W w) :
    Width (B ||| bit b) (W ||| bit w) k r := by
  refine ⟨bound_add s.black v.1,bound_add s.white t.1,
    (not_blocked.mpr ⟨white_add s.sep v.2.2,t.2.1⟩),?_⟩
  have := s.openCells
  have := mass_add B b
  have := mass_add W w
  omega

theorem Width.shift {B W k r w : Nat} (s : Width B W (k+1) r)
    (v : Vacant B W w) : Width B (W ||| bit w) k (r+1) := by
  refine ⟨s.black,bound_add s.white v.1,not_blocked.mpr ⟨s.sep,v.2.1⟩,?_⟩
  have := s.openCells
  have := mass_add W w
  omega

end Renju.Lower.Seg
