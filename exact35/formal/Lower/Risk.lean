import Lower.Histogram
import Lower.Straight

namespace Renju.Lower.Seg
open Geometry

structure Unblocked (B W i : Nat) : Prop where
  bound : i < 900
  valid : (line i).valid = true
  noWhite : W &&& (line i).cells = 0

structure Threat (B W b i : Nat) : Prop extends Unblocked B W i where
  weight_eq : weight B i = 4
  noEdge : B &&& (line i).ends = 0
  hole : (line i).cells.testBit b = true

@[inline] def openBand (s : Span) (B W : Nat) : Bool :=
  s.six && B &&& (s.tips ||| s.beyond) == 0 && W &&& s.tips == 0

structure Trap (B W b i : Nat) : Prop extends Unblocked B W i where
  weight_eq : weight B i = 3
  opened : openBand (line i) B W = true
  hole : (line i).mid.testBit b = true

theorem contains_key {a : Direction} {p : Nat} (hp : p < 225) (j : Fin 5) :
    (line (key a p)).cells.testBit (index a p j.val) = true := by
  rw [get_key hp]
  exact (marked _ _).mpr (mem_segment.mpr ⟨j,rfl⟩)

theorem unblocked_of {a : Direction} {p W : Nat} (B : Nat)
    (h : ∀ j : Fin 5, Inside a p j.val ∧ W.testBit (index a p j.val) = false) :
    Unblocked B W (key a p) := by
  have hp := base_inside (h 0).1
  refine ⟨bound_key hp,?_,?_⟩
  · rw [get_key hp]
    exact inside_iff.mpr (h 4).1
  · rw [get_key hp,disjoint]
    intro x hx
    obtain ⟨j,rfl⟩ := mem_segment.mp ((marked _ _).mp hx)
    exact (h j).2

theorem full_five {B b p : Nat} {a : Direction} (h : Five B b a p) :
    weight B (key a p) = 5 := by
  have hp := base_inside (h.1 0).1
  rw [weight_key hp,stones,List.filter_eq_self.mpr]
  · simp [segment]
  · intro x hx
    obtain ⟨j,rfl⟩ := mem_segment.mp hx
    exact (h.1 j).2

theorem threat_of {B W b p : Nat} {a : Direction} (sep : W &&& B = 0)
    (v : Vacant B W b) (h : Exact (B ||| bit b) b a p) : Threat B W b (key a p) := by
  have hp := base_inside (h.1.1 0).1
  have dis := white_add sep v.2.2
  have z : Unblocked B W (key a p) :=
    unblocked_of B fun j => ⟨(h.1.1 j).1,disjoint.mp dis _ (h.1.1 j).2⟩
  have hole : (line (key a p)).cells.testBit b = true := by
    obtain ⟨j,rfl⟩ := h.1.2
    exact contains_key hp j
  refine ⟨z,?_,?_,hole⟩
  · have t := full_five h.1
    rw [grow z.bound v.2.1,ite_eq_left hole] at t
    omega
  · have e : (B ||| bit b) &&& (line (key a p)).ends = 0 := by
      rw [get_key hp]
      exact clear_union.mpr ⟨no_edge h.2.1,no_edge h.2.2⟩
    exact (not_blocked.mp e).1

theorem threat_of_win {B W b : Nat} (sep : W &&& B = 0)
    (v : Vacant B W b) (h : (wins B).testBit b = true) :
    ∃ i, Threat B W b i := by
  obtain ⟨_,a,p,z⟩ := (wins_iff _ _).mp h
  exact ⟨_,threat_of sep v z⟩

theorem filled_weight {a : Direction} {p T : Nat} (hp : p < 225) (valid : ∀ j : Fin 5, Inside a p j.val) (e : T.testBit p = false)
    (h : ∀ j : Fin 5, 0 < j.val → T.testBit (index a p j.val) = true) :
    weight T (key a p) = 4 := by
  have full : Five (T ||| bit p) p a p := by
    refine ⟨?_,⟨0,zero_index _ _⟩⟩
    intro j
    refine ⟨valid j,?_⟩
    by_cases z : j.val = 0
    · simp [Nat.testBit_or,z,zero_index]
    · simp [Nat.testBit_or,h j (by omega)]
  have t := full_five full
  have hole := contains_key (a := a) hp 0
  change (line (key a p)).cells.testBit (index a p 0) = true at hole
  rw [zero_index] at hole
  rw [grow (bound_key hp) e,ite_eq_left hole] at t
  omega


theorem trap_of {B W b p : Nat} {a : Direction}
    (v : Vacant B W b) (op : Straight.OpenSix B W a p)
    (h : Straight.Fills B b a p) : Trap B W b (key a p) := by
  have hp := base_inside (op.1 0).1
  have ev (j : Fin 5) : Inside a p j.val ∧ W.testBit (index a p j.val) = false :=
    op.1 ⟨j.val,by omega⟩
  have clear5 := unblocked_of B ev
  obtain ⟨j,hj,hej⟩ := h.1
  have ne : b ≠ p := by
    rw [← hej,Windows.number]
    have t : 0 < Windows.stride a := by cases a <;> decide
    have := Nat.mul_pos hj t
    omega
  have hole := contains_key (a := a) hp j
  rw [hej] at hole
  refine ⟨clear5,?_,?_,?_⟩
  · have z : (B ||| bit b).testBit p = false := by simp [Nat.testBit_or,op.2.1,ne]
    have t := filled_weight hp (fun i => (ev i).1) z h.2
    rw [grow clear5.bound v.2.1,ite_eq_left hole] at t
    omega
  · have tip {T x : Nat} (e : T.testBit x = false) : T &&& bit x = 0 := by
      rw [disjoint]; intro q hq; simp at hq; rwa [← hq]
    have wl := (op.1 0).2
    change W.testBit (index a p 0) = false at wl
    rw [zero_index] at wl
    rw [get_key hp]
    simp only [openBand,make,Bool.and_eq_true,beq_iff_eq,clear_union]
    exact ⟨⟨inside_iff.mpr (op.1 5).1,⟨⟨tip op.2.1,tip op.2.2.1⟩,
      ⟨no_edge op.2.2.2.1,no_edge op.2.2.2.2⟩⟩⟩,tip wl,tip (op.1 5).2⟩
  · rw [get_key hp] at hole ⊢
    simp only [make,without_test,bit_test,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
    exact ⟨hole,Ne.symm ne⟩

theorem Hist.Good.member {s : Hist} {B W i n : Nat} (gs : s.Good B W)
    (z : Unblocked B W i) (hn : n ≤ 4) (e : weight B i = n) :
    (s.get n).testBit i = true := (gs i z.bound n hn).mpr ⟨z.valid,z.noWhite,e⟩

theorem Hist.Good.threat {s : Hist} {B W b i : Nat} (gs : s.Good B W)
    (z : Threat B W b i) : s.f.testBit i = true :=
  gs.member z.toUnblocked (by decide : 4 ≤ 4) z.weight_eq

theorem Hist.Good.trap {s : Hist} {B W b i : Nat} (gs : s.Good B W)
    (z : Trap B W b i) : s.h.testBit i = true :=
  gs.member z.toUnblocked (by decide : 3 ≤ 4) z.weight_eq

end Renju.Lower.Seg
