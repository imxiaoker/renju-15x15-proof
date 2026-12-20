import Lower.Transitions

/-! Compute the shared retention mask once. With a hidden Black move, White's
stone blocks Black windows but never promotes them to the next bucket.
Only the 900 observable bits occur in Hist.Good. -/
namespace Renju.Lower.Seg.Position

def allWindows : Nat := 2^900 - 1

@[inline] def advanceMask (s : Hist) (keep hit : Nat) : Hist :=
  ⟨s.z &&& keep, (s.o &&& keep) ||| (s.z &&& hit),
    (s.t &&& keep) ||| (s.o &&& hit), (s.h &&& keep) ||| (s.t &&& hit),
    (s.f &&& keep) ||| (s.h &&& hit)⟩

@[inline] def onlyMask (s : Hist) (keep : Nat) : Hist :=
  ⟨s.z &&& keep,s.o &&& keep,s.t &&& keep,s.h &&& keep,s.f &&& keep⟩

def quickPlay (a : Position) (b w : Nat) : Position :=
  let x := touched b
  let y := touched w
  let drop := x ||| y
  let keep := allWindows ^^^ drop
  ⟨a.B ||| bit b, a.W ||| bit w, advanceMask a.p keep (drop ^^^ y),
    advanceMask a.q keep (drop ^^^ x)⟩

def quickHide (a : Position) (w : Nat) : Position :=
  let y := touched w
  let keep := allWindows ^^^ y
  ⟨a.B, a.W ||| bit w, onlyMask a.p keep, advanceMask a.q keep y⟩

/-- Agreement of every observable bit suffices, even with extra high bits. -/
def Eq900 (s t : Hist) : Prop := ∀ i, i < 900 → ∀ j, j ≤ 4 →
  (s.get j).testBit i = (t.get j).testBit i

theorem Eq900.good {s t : Hist} {B W : Nat}
    (h : Eq900 s t) (g : t.Good B W) : s.Good B W := by
  intro i hi j hj
  rw [h i hi j hj]
  exact g i hi j hj

set_option exponentiation.threshold 1024 in
theorem keep_bit {i : Nat} (hi : i < 900) (x : Nat) :
    (allWindows ^^^ x).testBit i = !x.testBit i := by
  rw [allWindows,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true hi]
  cases x.testBit i <;> rfl

theorem from_drop (x y : Nat) : ((x ||| y) ^^^ y) = without x y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,Nat.testBit_or,without_test]
  cases x.testBit i <;> cases y.testBit i <;> rfl

theorem promote_ok (s : Hist) (x y : Nat) :
    Eq900 (advanceMask s (allWindows ^^^ (x ||| y)) ((x ||| y) ^^^ y)) (s.next x y) := by
  rw [from_drop]
  intro i hi j hj
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;>
    simp only [Hist.get,advanceMask,Hist.next,advance,Nat.testBit_or,
      Nat.testBit_and,keep_bit hi,without_test]

theorem block_ok (s : Hist) (x : Nat) :
    Eq900 (onlyMask s (allWindows ^^^ x)) (s.next 0 x) := by
  intro i hi j hj
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;>
    simp [Hist.get,onlyMask,Hist.next,advance,keep_bit hi]

theorem set_ok (s : Hist) (x : Nat) :
    Eq900 (advanceMask s (allWindows ^^^ x) x) (s.next x 0) := by
  simpa using promote_ok s x 0

theorem Good.quickStep {a : Position} {k r b w : Nat} (h : a.Good (k+1) r)
    (v : Vacant a.B a.W b) (t : Vacant (a.B ||| bit b) a.W w) :
    (quickPlay a b w).Good k r := by
  have g := h.step v t
  refine ⟨g.width,(promote_ok _ _ _).good g.black,?_⟩
  have q := (promote_ok a.q (touched w) (touched b)).good g.white
  rw [Nat.or_comm (touched w) (touched b)] at q
  exact q

theorem Good.quickShift {a : Position} {k r w : Nat} (h : a.Good (k+1) r)
    (v : Vacant a.B a.W w) : (quickHide a w).Good k (r+1) := by
  have g := h.shift v
  exact ⟨g.width,(block_ok _ _).good g.black,(set_ok _ _).good g.white⟩

end Renju.Lower.Seg.Position
