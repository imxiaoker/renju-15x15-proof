import Lower.Straight

/-! Bit-parallel test of the two-turn shortcut, including exact upper
and lower board edges. For each direction an output bit denotes the start
of a six-cell interval. All intervals in one direction are checked at once. -/
namespace Renju.Lower.Straight
open Geometry Windows

private def valid (a : Direction) (k : Int) (p : Nat) : Bool :=
  decide (0 ≤ col a p k ∧ col a p k < 15 ∧ 0 ≤ row a p k ∧ row a p k < 15)

private def mask (a : Direction) (k : Int) : Nat :=
  (List.range 225).foldl (fun s p => if valid a k p then s ||| bit p else s) 0

private structure Edges where
  starts : Nat
  left : Nat
  right : Nat

private def make (a : Direction) : Edges := ⟨mask a 5,mask a (-1),mask a 6⟩

/-- Closed constants avoid recomputing geometry in each position. -/
private def east := make .east
private def south := make .south
private def sw := make .sw
private def se := make .se

@[inline] private def edges : Direction → Edges
  | .east => east
  | .south => south
  | .sw => sw
  | .se => se

private theorem edges_eq (a : Direction) : edges a = make a := by cases a <;> rfl

private theorem mask_hit (a : Direction) (k : Int) (p : Nat) :
    (mask a k).testBit p = true ↔ p < 225 ∧ Inside a p k := by
  have fold (l : List Nat) (s : Nat) :
      (l.foldl (fun m x => if valid a k x then m ||| bit x else m) s).testBit p = true ↔
      s.testBit p = true ∨ p ∈ l ∧ valid a k p = true := by
    induction l generalizing s with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih]
      split <;> simp only [List.mem_cons,Nat.testBit_or,bit_test,
        decide_eq_true_eq,Bool.or_eq_true] <;> grind
  rw [mask,fold]
  simp [valid,Inside]

/-- At least three of the four interior bits, grouped as two adjacent pairs. -/
@[inline] def triples (d B : Nat) : Nat :=
  let u := B >>> d
  let v := B >>> (2*d)
  let w := B >>> (3*d)
  let x := B >>> (4*d)
  ((u &&& v) &&& (w ||| x)) ||| ((u ||| v) &&& (w &&& x))

@[inline] def obstruction (a : Direction) (B W : Nat) : Nat :=
  let d := stride a
  let m := edges a
  let outside := (m.left &&& (B <<< d)) ||| (m.right &&& (B >>> (6*d)))
  let tips := B ||| (B >>> (5*d))
  let white := W ||| (W >>> d) ||| (W >>> (2*d)) |||
    (W >>> (3*d)) ||| (W >>> (4*d)) ||| (W >>> (5*d))
  tips ||| outside ||| white

@[inline] def risk (a : Direction) (B W : Nat) : Nat :=
  let s := (edges a).starts &&& triples (stride a) B
  if s == 0 then 0 else without s (obstruction a B W)

def closed (B W : Nat) : Bool :=
  risk .east B W == 0 && risk .south B W == 0 &&
  risk .sw B W == 0 && risk .se B W == 0

private theorem raw_triple {B b p d : Nat} (hd : 0 < d)
    (h₁ : (B ||| bit b).testBit (d+p) = true)
    (h₂ : (B ||| bit b).testBit (2*d+p) = true)
    (h₃ : (B ||| bit b).testBit (3*d+p) = true)
    (h₄ : (B ||| bit b).testBit (4*d+p) = true) :
    (triples d B).testBit p = true := by
  simp only [triples,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,
    bit_test,decide_eq_true_eq,Bool.and_eq_true,Bool.or_eq_true] at h₁ h₂ h₃ h₄ ⊢
  grind

theorem triple_of_fills {B b p : Nat} {a : Direction} (h : Fills B b a p) :
    (triples (stride a) B).testBit p = true := by
  have t (j : Fin 5) (hj : 0 < j.val) := h.2 j hj
  have u := t 1 (by decide)
  have v := t 2 (by decide)
  have w := t 3 (by decide)
  have x := t 4 (by decide)
  simp only [number] at u v w x
  exact raw_triple (b := b) (stride_pos a) (by simpa using u) v w x

private theorem before_index (a : Direction) (p : Nat) :
    index a p (-1) = p - stride a := by
  have := Nat.mod_add_div p 15
  cases a <;> simp [index, row, col, stride, Direction.dx, Direction.dy] <;> omega

theorem unobstructed {B W p : Nat} {a : Direction} (h : OpenSix B W a p) :
    (obstruction a B W).testBit p = false := by
  have t (j : Fin 6) := (h.1 j).2
  have u := t 0
  have v := t 1
  have w := t 2
  have x := t 3
  have y := t 4
  have z := t 5
  have tip := h.2.2.1
  have left := h.2.2.2.1
  have right := h.2.2.2.2
  simp only [Occupied,before_index,show index a p 6 = 6*stride a+p from number a p 6] at left right
  rw [show index a p 5 = 5*stride a+p from number a p 5] at tip
  simp only [number] at u v w x y z
  simp at u v w x y z
  simp only [obstruction,edges_eq,make,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft,Bool.eq_false_iff,Ne,Bool.and_eq_true,Bool.or_eq_true,mask_hit]
  grind only [OpenSix]

theorem risk_hit {B W b p : Nat} {a : Direction}
    (h : OpenSix B W a p) (f : Fills B b a p) : (risk a B W).testBit p = true := by
  have start : (edges a).starts.testBit p = true := by
    simp only [edges_eq,make,mask_hit]
    have inside := (h.1 0).1
    simp [Inside,row,col] at inside
    exact ⟨by omega,(h.1 5).1⟩
  have s : ((edges a).starts &&& triples (stride a) B).testBit p = true := by
    simp [Nat.testBit_and,start,triple_of_fills f]
  unfold risk
  dsimp only
  split
  · rename_i eq
    rw [beq_iff_eq] at eq
    simp [eq] at s
  · simp [s,unobstructed h]

theorem closed_sound {B W : Nat} (h : closed B W = true)
    (a : Direction) (p : Nat) (o : OpenSix B W a p) (b : Nat) : ¬ Fills B b a p := by
  intro f
  have r := risk_hit o f
  simp only [closed,Bool.and_eq_true,beq_iff_eq] at h
  cases a <;> simp [h.1.1.1,h.1.1.2,h.1.2,h.2] at r


@[inline] def interior (d s : Nat) : Nat :=
  if s == 0 then 0 else
    (s <<< d) ||| (s <<< (2*d)) ||| (s <<< (3*d)) ||| (s <<< (4*d))

/-- In a position with no immediate Black win, only the indicated moves
can require further checks. Interior projections may include occupied bits. -/
def danger (B W : Nat) : Nat :=
  interior 1 (risk .east B W) ||| interior 15 (risk .south B W) |||
  interior 14 (risk .sw B W) ||| interior 16 (risk .se B W)

private theorem projected {d s p : Nat} (h : s.testBit p = true)
    (j : Fin 5) (hj : 0 < j.val) : (interior d s).testBit (j.val*d+p) = true := by
  have nz : s ≠ 0 := by intro e; simp [e] at h
  simp only [interior,beq_iff_eq,nz,ite_false,Nat.testBit_or,Nat.testBit_shiftLeft,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  have u : j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
  rcases u with e|e|e|e <;> simp [e,h]

theorem danger_hit {B W b p : Nat} {a : Direction}
    (o : OpenSix B W a p) (f : Fills B b a p) : (danger B W).testBit b = true := by
  obtain ⟨j,hj,v⟩ := f.1
  have t := projected (d := stride a) (risk_hit o f) j hj
  rw [← number,v] at t
  cases a <;> simp [stride,Direction.dx,Direction.dy] at t <;>
    simp [danger,Nat.testBit_or,t]

@[inline] def wellFormed (B W : Nat) : Bool :=
  decide (B < 2^225) && W &&& B == 0 && twoEmpty (free B W) && clear B W

/-- Fastest path, used at ordinary two-turn terminals. -/
def quick (B W : Nat) : Bool := wellFormed B W && closed B W

theorem quick_sound {B W : Nat} (h : quick B W = true) : Holds 2 B W := by
  simp only [quick,wellFormed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact safe h.1.1.1.1 h.1.1.1.2 h.1.2 h.1.1.2 (fun a p o b _ => closed_sound h.2 a p o b)

theorem away {B W b : Nat} (h : wellFormed B W = true) (v : Vacant B W b)
    (outside : (danger B W).testBit b = false) : Answer 1 B W b := by
  simp only [wellFormed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  intro legal
  obtain ⟨w,vw,ok⟩ := safeAt h.1.1.1 h.1.1.2 h.2 h.1.2 v legal
    (fun _ _ o f => Bool.false_ne_true (outside.symm.trans (danger_hit o f)))
  exact ⟨w,vw,Or.inr ok⟩

/-- Tag 251: White has an immediate win at b. Check just that blocking move. -/
def forced (B W b : Nat) : Bool :=
  wellFormed B W && (free B W).testBit b && whiteWin W b && !(danger B W).testBit b

theorem forced_sound {B W b : Nat} (h : forced B W b = true) : Holds 2 B W := by
  simp only [forced,Bool.and_eq_true,Bool.not_eq_true'] at h
  have v := free_iff.mp h.1.1.2
  have valid := h.1.1.1
  simp only [wellFormed,Bool.and_eq_true] at valid
  exact uniqueWhite valid.2 v h.1.2 (away h.1.1.1 v h.2)

/-- General terminal check. If there is any way to make a straight four,
test only those moves. A double-four that also makes a straight four can
still be excluded here by the full foul predicate. -/
def finish (B W : Nat) : Bool :=
  wellFormed B W && every (free B W &&& danger B W) (singleCheck B W)

theorem finish_sound {B W : Nat} (h : finish B W = true) : Holds 2 B W := by
  rw [finish,Bool.and_eq_true] at h
  have valid := h.1
  simp only [wellFormed,Bool.and_eq_true] at valid
  rw [Holds]
  intro b vb
  refine ⟨noWin valid.2 b vb,fun legal => Or.inr ?_⟩
  cases dangerB : (danger B W).testBit b with
  | false => exact away h.1 vb dangerB legal
  | true =>
    have mem : (free B W &&& danger B W).testBit b = true := by
      simp [Nat.testBit_and,free_iff.mpr vb,dangerB]
    have ok := every_sound h.2 mem
    simp only [singleCheck,legal,Bool.or_false] at ok
    obtain ⟨w,vw,rest⟩ := blockOne_sound ok
    exact ⟨w,vw,Or.inr rest⟩

end Renju.Lower.Straight
