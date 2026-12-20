import Lower.Forks

/-! A Black stone outside every unblocked five-cell interval with at least
two prior Black stones cannot create a new winning point in two more turns.
The test deliberately allows wraparound as a conservative overestimate. -/
namespace Renju.Lower.Windows
open Geometry

@[inline] def spread (d t : Nat) : Nat :=
  t ||| (t <<< d) ||| (t <<< (2*d)) ||| (t <<< (3*d)) ||| (t <<< (4*d))

@[inline] def anyHit (d t : Nat) : Nat :=
  t ||| (t >>> d) ||| (t >>> (2*d)) ||| (t >>> (3*d)) ||| (t >>> (4*d))

@[inline] def two (d t : Nat) : Nat :=
  let b := t >>> d
  let c := t >>> (2*d)
  let e := t >>> (3*d)
  let f := t >>> (4*d)
  (t &&& b) ||| (e &&& f) ||| ((t ||| b) &&& (e ||| f)) |||
    (c &&& (t ||| b ||| e ||| f))

@[inline] def lines (d B W : Nat) : Nat :=
  let s := two d B
  if s == 0 then 0 else spread d (without s (anyHit d W))

def zone (B W : Nat) : Nat :=
  lines 1 B W ||| lines 15 B W ||| lines 14 B W ||| lines 16 B W

def stride (a : Direction) := (15*a.dy+a.dx).toNat

theorem number (a : Direction) (p k : Nat) :
    index a p k = k * stride a + p := by
  have := Nat.mod_add_div p 15
  cases a <;> simp [index, row, col, stride, Direction.dx, Direction.dy] <;> omega

private def five (d t : Nat) : Nat :=
  t &&& (t >>> d) &&& (t >>> (2*d)) &&& (t >>> (3*d)) &&& (t >>> (4*d))

private def four (d t : Nat) : Nat :=
  let b := t >>> d
  let c := t >>> (2*d)
  let e := t >>> (3*d)
  let f := t >>> (4*d)
  let l := t &&& b
  let r := e &&& f
  (l &&& r) ||| (c &&& ((l &&& (e ||| f)) ||| ((t ||| b) &&& r)))

private def three (d t : Nat) : Nat :=
  let b := t >>> d
  let c := t >>> (2*d)
  let e := t >>> (3*d)
  let f := t >>> (4*d)
  let l := t &&& b
  let r := e &&& f
  (l &&& (e ||| f)) ||| ((t ||| b) &&& r) |||
    (c &&& (l ||| r ||| ((t ||| b) &&& (e ||| f))))

private theorem drop5 {d s p x : Nat} (hd : d > 0)
    (h : (five d (s ||| bit x)).testBit p = true) :
    (four d s).testBit p = true := by
  simp only [five,four,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,
    bit_test,decide_eq_true_eq,Bool.and_eq_true,Bool.or_eq_true] at h ⊢
  grind

private theorem drop4 {d s p x : Nat} (hd : d > 0)
    (h : (four d (s ||| bit x)).testBit p = true) :
    (three d s).testBit p = true := by
  simp only [three,four,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,
    bit_test,decide_eq_true_eq,Bool.and_eq_true,Bool.or_eq_true] at h ⊢
  grind

private theorem drop3 {d s p x : Nat} (hd : d > 0)
    (h : (three d (s ||| bit x)).testBit p = true) :
    (two d s).testBit p = true := by
  simp only [three,two,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,
    bit_test,decide_eq_true_eq,Bool.and_eq_true,Bool.or_eq_true] at h ⊢
  grind

private theorem allCells {S y p : Nat} {a : Direction}
    (h : Five S y a p) : (five (stride a) S).testBit p = true := by
  have t (j : Fin 5) := (h.1 j).2
  have u := t 0
  have v := t 1
  have w := t 2
  have e := t 3
  have f := t 4
  simp only [number] at u v w e f
  simp [five,Nat.testBit_and,Nat.testBit_shiftRight] at u v w e f ⊢
  exact ⟨⟨⟨⟨u,v⟩,w⟩,e⟩,f⟩

private theorem noneWhite {S W y p : Nat} {a : Direction}
    (h : Five S y a p) (sep : W &&& S = 0) : (anyHit (stride a) W).testBit p = false := by
  have t (j : Fin 5) : W.testBit (index a p j.val) = false := by
    have eq := congrArg (fun n : Nat => n.testBit (index a p j.val)) sep
    simpa [Nat.testBit_and,(h.1 j).2] using eq
  have u := t 0
  have v := t 1
  have w := t 2
  have e := t 3
  have f := t 4
  simp only [number] at u v w e f
  simp [anyHit,Nat.testBit_or,Nat.testBit_shiftRight] at u v w e f ⊢
  exact ⟨⟨⟨⟨u,v⟩,w⟩,e⟩,f⟩

private theorem project {p t d : Nat} (h : t.testBit p = true) (i : Fin 5) :
    (spread d t).testBit (i.val*d+p) = true := by
  simp only [spread,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq]
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
  rcases hi with a|a|a|a|a <;> simp [a,h]

theorem zone_hit {B W b x y p : Nat} {a : Direction}
    (h : Five (B ||| bit b ||| bit x ||| bit y) y a p)
    (sep : W &&& (B ||| bit b ||| bit x ||| bit y) = 0)
    (i : Fin 5) : (zone B W).testBit (index a p i.val) = true := by
  have hd : stride a > 0 := by cases a <;> decide
  have t := drop3 hd (drop4 hd (drop5 hd (allCells h)))
  have ok : (without (two (stride a) B) (anyHit (stride a) W)).testBit p = true := by
    simp only [without_test,t,noneWhite h sep]; rfl
  have nz : two (stride a) B ≠ 0 := by intro he; simp [he] at t
  have axis : (lines (stride a) B W).testBit (index a p i.val) = true := by
    simp only [lines,beq_iff_eq,nz,ite_false,number]
    exact project ok i
  cases a <;> simp [stride,Direction.dx,Direction.dy] at axis <;>
    simp [zone,Nat.testBit_or,axis]

theorem remove {B W b x y p : Nat} {a : Direction}
    (out : (zone B W).testBit b = false)
    (sep : W &&& (B ||| bit b ||| bit x ||| bit y) = 0)
    (h : Exact (B ||| bit b ||| bit x ||| bit y) y a p) :
    Exact (B ||| bit x ||| bit y) y a p := by
  have subcell {i : Int} (v : Occupied (B ||| bit x ||| bit y) a p i) :
      Occupied (B ||| bit b ||| bit x ||| bit y) a p i := by
    refine ⟨v.1,?_⟩
    have z := v.2
    simp only [Nat.testBit_or,Bool.or_eq_true] at z ⊢
    grind
  refine ⟨⟨?_,h.1.2⟩,fun before => h.2.1 (subcell before),
    fun after => h.2.2 (subcell after)⟩
  intro i
  have ne : b ≠ index a p i.val := by
    intro e
    have z := zone_hit h.1 sep i
    rw [← e,out] at z
    contradiction
  exact ⟨(h.1.1 i).1,by simpa [Nat.testBit_or,ne] using (h.1.1 i).2⟩

end Renju.Lower.Windows
