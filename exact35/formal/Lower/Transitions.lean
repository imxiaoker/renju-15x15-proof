import Lower.White

namespace Renju.Lower.Seg

theorem Hist.good_set {s : Hist} {B W b : Nat} (ok : s.Good B W)
    (vb : b < 225) (v : B.testBit b = false) :
    (s.next (touched b) 0).Good (B ||| bit b) W := by
  intro i hi j hj
  have old := ok i hi
  have z := old 0 (by decide)
  have o := old 1 (by decide)
  have t := old 2 (by decide)
  have h := old 3 (by decide)
  have f := old 4 (by decide)
  simp only [Hist.get] at z o t h f
  have js : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases js with rfl|rfl|rfl|rfl|rfl <;>
    simp only [Hist.get,Hist.next,advance,without_test,Nat.testBit_or,Nat.testBit_and,
      Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,
      Nat.zero_testBit,touched_bit hi vb,grow hi v,z,o,t,h,f] <;>
    grind


theorem Hist.good_block {s : Hist} {B W w : Nat} (ok : s.Good B W)
    (vw : w < 225) : (s.next 0 (touched w)).Good B (W ||| bit w) := by
  intro i hi j hj
  have old := ok i hi
  have z := old 0 (by decide)
  have o := old 1 (by decide)
  have t := old 2 (by decide)
  have h := old 3 (by decide)
  have f := old 4 (by decide)
  simp only [Hist.get] at z o t h f
  have js : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases js with rfl|rfl|rfl|rfl|rfl <;>
    simp only [Hist.get,Hist.next,advance,without_test,Nat.testBit_or,Nat.testBit_and,
      Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,
      Nat.zero_testBit,touched_bit hi vw,not_blocked,z,o,t,h,f] <;>
    grind


structure Position where
  B : Nat
  W : Nat
  p : Hist
  q : Hist
  deriving Inhabited

namespace Position
def initial (B W : Nat) : Position := ⟨B,W,start B W,start W B⟩

structure Good (a : Position) (k r : Nat) : Prop where
  width : Width a.B a.W k r
  black : a.p.Good a.B a.W
  white : a.q.Good a.W a.B

theorem initial_ok {B W k : Nat} (h : ample B W k = true) : (initial B W).Good k 0 :=
  ⟨ample_ok h,start_good _ _,start_good _ _⟩

@[inline] def play (a : Position) (b w : Nat) : Position :=
  let X := touched b
  let Y := touched w
  ⟨a.B ||| bit b,a.W ||| bit w,a.p.next X Y,a.q.next Y X⟩

@[inline] def hideMove (a : Position) (w : Nat) : Position :=
  let Y := touched w
  ⟨a.B,a.W ||| bit w,a.p.next 0 Y,a.q.next Y 0⟩

theorem Good.step {a : Position} {k r b w : Nat} (g : a.Good (k+1) r)
    (v : Vacant a.B a.W b) (t : Vacant (a.B ||| bit b) a.W w) :
    (a.play b w).Good k r :=
  ⟨g.width.step v t,Hist.good_next g.black v.1 t.1 v.2.1,Hist.good_next g.white t.1 v.1 t.2.2⟩

theorem Good.shift {a : Position} {k r w : Nat} (g : a.Good (k+1) r)
    (v : Vacant a.B a.W w) : (a.hideMove w).Good k (r+1) :=
  ⟨g.width.shift v,Hist.good_block g.black v.1,Hist.good_set g.white v.1 v.2.2⟩

end Position

theorem Width.real {B W k r : Nat} {g : Guard} {xs : List Nat}
    (h : Width B W k r) (f : Fits B W r g xs) : Width (place B xs) W k 0 := by
  refine ⟨bound_hidden h.black f.free,h.white,place_sep h.sep f,?_⟩
  have := h.openCells
  have := f.size
  have := mass_hidden B xs
  omega

theorem Width.space {B W k r : Nat} (h : Width B W (k+1) r) :
    twoEmpty (free B W) = true :=
  two_gaps (by have := h.openCells; omega)

end Renju.Lower.Seg
