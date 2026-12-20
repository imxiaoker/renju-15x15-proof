import Lower.BundleWordsFinalState

/-! Initialize the histogram and boundary masks at a root or orientation
change by inserting only the stones that are actually on the board. -/
namespace Renju.Lower.WordsFinal.Sparse
open Seg

structure Stats where
  p : Seg.Hist
  q : Seg.Hist
  m : Filters.Active

def empty : Stats := ⟨Seg.start 0 0,Seg.start 0 0,Filters.init 0 0⟩

def insertBlack (b : Nat) (a : Stats) : Stats :=
  let t := touched b
  ⟨a.p.next t 0,a.q.next 0 t,
    ⟨a.m.straight &&& Filters.bOkay b,a.m.unopposed &&& Filters.eOkay b⟩⟩

def insertWhite (w : Nat) (a : Stats) : Stats :=
  let t := touched w
  ⟨a.p.next 0 t,a.q.next t 0,Filters.hide a.m w⟩

structure Good (a : Stats) (B W : Nat) : Prop where
  black : a.p.Good B W
  white : a.q.Good W B
  masks : Filters.Good a.m B W

theorem empty_good : Good empty 0 0 :=
  ⟨start_good _ _,start_good _ _,Filters.init_good _ _⟩

private theorem at_grid (f : Nat → Nat → Bool) {i b : Nat} (hi : i < 900) (hb : b < 225) :
    (grid (fun x => collect (f x)) b).testBit i = f b i := by
  rw [grid_get _ hb]
  exact Bool.eq_iff_iff.mpr (collect_iff hi)

theorem insertBlack_good {a : Stats} {B W b : Nat} (g : Good a B W)
    (hb : b < 225) (free : B.testBit b = false) : Good (insertBlack b a) (B ||| bit b) W := by
  refine ⟨Hist.good_set g.black hb free,Hist.good_block g.white hb,⟨?_,?_⟩⟩
  · intro i hi
    apply Bool.eq_iff_iff.mpr
    have update : (Filters.bOkay b).testBit i =
        !((line i).tips ||| (line i).beyond).testBit b :=
      at_grid (fun x j => !((line j).tips ||| (line j).beyond).testBit x) hi hb
    simp only [insertBlack,Nat.testBit_and,update,g.masks.straight_bit i hi,openBand,
      Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,not_blocked]
    grind only
  · intro i hi
    apply Bool.eq_iff_iff.mpr
    have update : (Filters.eOkay b).testBit i = !(line i).ends.testBit b :=
      at_grid (fun x j => !(line j).ends.testBit x) hi hb
    simp only [insertBlack,Nat.testBit_and,update,g.masks.ends_bit i hi,unopposed,
      Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,not_blocked]

theorem insertWhite_good {a : Stats} {B W w : Nat} (g : Good a B W)
    (hw : w < 225) (free : W.testBit w = false) : Good (insertWhite w a) B (W ||| bit w) :=
  ⟨Hist.good_block g.black hw,Hist.good_set g.white hw free,Filters.hide_good g.masks hw⟩

@[specialize] private def populate (add : Nat → Stats → Stats) (a : Stats) : Nat → Nat → Stats
  | 0, _ => a
  | n+1, q =>
    if q == 0 then a else
    let b := q.log2
    add b (populate add a n (q ^^^ bit b))

private theorem tail {q n : Nat} (h : q < 2^(n+1)) (nz : q ≠ 0) :
    q ^^^ bit q.log2 < 2^n := by
  have top := Nat.testBit_log2 nz
  have ht := (Nat.log2_lt nz).mpr h
  by_cases z : q ^^^ bit q.log2 = 0
  · rw [z]; exact Nat.two_pow_pos n
  apply (Nat.log2_lt z).mp
  let i := (q ^^^ bit q.log2).log2
  have ti := Nat.testBit_log2 z
  have ne : q.log2 ≠ i := by
    intro eq
    change (q ^^^ bit q.log2).testBit i = true at ti
    rw [← eq] at ti
    simp [Nat.testBit_xor,top] at ti
  have hq : q.testBit i = true := by
    change (q ^^^ bit q.log2).testBit i = true at ti
    simpa only [Nat.testBit_xor,bit_test,decide_eq_false ne,Bool.xor_false] using ti
  have le : i ≤ q.log2 := by
    apply Nat.le_of_not_gt
    intro lt
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow ((Nat.log2_lt nz).mp lt)).symm.trans hq)
  change i < n
  omega

private theorem populate_good {add : Nat → Stats → Stats} {a : Stats}
    {P : Stats → Nat → Prop} (emptyState : P a 0)
    (step : ∀ {s x b}, P s x → b < 225 → x.testBit b = false → P (add b s) (x ||| bit b))
    {n q : Nat} (hn : n ≤ 225) (h : q < 2^n) : P (populate add a n q) q := by
  induction n generalizing q with
  | zero =>
    have z : q = 0 := by simp at h; omega
    subst q
    exact emptyState
  | succ n ih =>
    rw [populate]
    split
    · rename_i eq
      rw [beq_iff_eq] at eq
      subst q
      exact emptyState
    · rename_i nz
      rw [beq_iff_eq] at nz
      have top := Nat.testBit_log2 nz
      have prev := ih (by omega) (tail h nz)
      have hb : q.log2 < 225 := Nat.lt_of_lt_of_le ((Nat.log2_lt nz).mpr h) hn
      have hole : (q ^^^ bit q.log2).testBit q.log2 = false := by simp [Nat.testBit_xor,top]
      have final := step prev hb hole
      have eq : (q ^^^ bit q.log2) ||| bit q.log2 = q := by
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases e : q.log2 = i
        · subst i; simp [Nat.testBit_or,top]
        · simp [Nat.testBit_or,Nat.testBit_xor,e]
      rw [eq] at final
      exact final

def load (B W : Nat) : Stats :=
  populate insertWhite (populate insertBlack empty 225 B) 225 W

theorem load_good {B W : Nat} (hb : B < 2^225) (hw : W < 2^225) : Good (load B W) B W := by
  have black := populate_good (add := insertBlack) (P := fun s b => Good s b 0)
    empty_good insertBlack_good (Nat.le_refl _) hb
  exact populate_good (add := insertWhite) (P := fun s w => Good s B w)
    black insertWhite_good (Nat.le_refl _) hw

def initial (B W : Nat) : WordsFinal.Position :=
  let v := load B W
  ⟨B,W,Words.Hist.pack v.p,Words.Hist.pack v.q,v.m⟩

theorem initial_ok {B W k : Nat} (h : Seg.ample B W k = true) :
    (initial B W).Good k 0 := by
  have width := Seg.ample_ok h
  have g := load_good width.black width.white
  exact ⟨⟨width,(Words.Hist.pack_ok _).good g.black,
    (Words.Hist.pack_ok _).good g.white⟩,g.masks⟩

end Renju.Lower.WordsFinal.Sparse
