import Lower.Windows

/-! Bit index 225*a+p describes the five starting at p on axis a.
Only actual on-board intervals are used. The tables also describe the
six-cell extension at the positive end of each interval. -/
namespace Renju.Lower.Seg
open Geometry

def num : Direction → Nat
  | .east => 0 | .south => 1 | .sw => 2 | .se => 3

def axis (i : Nat) : Direction :=
  match i / 225 with
  | 0 => .east | 1 => .south | 2 => .sw | _ => .se

def key (a : Direction) (p : Nat) := 225 * num a + p

@[simp] theorem axis_key {a : Direction} {p : Nat} (h : p < 225) : axis (key a p) = a := by
  have eq : key a p / 225 = num a := by unfold key; omega
  rw [axis,eq]
  cases a <;> rfl

@[simp] theorem start_key {a : Direction} {p : Nat} (h : p < 225) : key a p % 225 = p := by
  unfold key; omega

theorem bound_key {a : Direction} {p : Nat} (h : p < 225) : key a p < 900 := by
  cases a <;> simp [key,num] <;> omega

def mark (L : List Nat) : Nat := L.foldr (fun x m => bit x ||| m) 0

@[simp] theorem marked (L : List Nat) (x : Nat) : (mark L).testBit x = true ↔ x ∈ L := by
  induction L with
  | nil => simp [mark]
  | cons y L ih =>
    rw [show mark (y::L) = bit y ||| mark L from rfl]
    simp only [Nat.testBit_or,Bool.or_eq_true,bit_test,decide_eq_true_eq,ih,List.mem_cons]; grind

def segment (a : Direction) (p : Nat) : List Nat :=
  (List.finRange 5).map fun j => index a p (j.val : Int)

theorem mem_segment {a : Direction} {p x : Nat} :
    x ∈ segment a p ↔ ∃ j : Fin 5, index a p j.val = x := by
  simp [segment]

theorem uniq (a : Direction) (p : Nat) : (segment a p).Nodup := by
  have pos : 0 < Windows.stride a := by cases a <;> decide
  apply List.pairwise_map.mpr
  apply (List.nodup_finRange 5).imp
  intro i j ne eq
  simp only [Windows.number,Nat.add_right_cancel_iff] at eq
  exact ne (Fin.ext (Nat.eq_of_mul_eq_mul_right pos eq))

def inside (a : Direction) (p : Nat) (j : Int) :=
  decide (0 ≤ col a p j ∧ col a p j < 15 ∧ 0 ≤ row a p j ∧ row a p j < 15)

@[simp] theorem inside_iff {a : Direction} {p : Nat} {j : Int} :
    inside a p j = true ↔ Inside a p j := by simp [inside, Inside]

def edge (a : Direction) (p : Nat) (j : Int) : Nat :=
  if inside a p j then bit (index a p j) else 0

structure Span where
  valid : Bool
  six : Bool
  cells : Nat
  ends : Nat
  mid : Nat
  tips : Nat
  beyond : Nat
  deriving Inhabited

def make (a : Direction) (p : Nat) : Span :=
  let s := mark (segment a p)
  ⟨inside a p 4, inside a p 5, s, edge a p (-1) ||| edge a p 5,
    without s (bit p), bit p ||| bit (index a p 5), edge a p (-1) ||| edge a p 6⟩

def table : Array Span :=
  (Array.range 900).map fun i => make (axis i) (i%225)

@[inline] def line (i : Nat) : Span := table[i]?.getD default

theorem get {i : Nat} (hi : i < 900) : line i = make (axis i) (i%225) := by
  simp [line,table,hi]

theorem get_key {a : Direction} {p : Nat} (h : p < 225) :
    line (key a p) = make a p := by rw [get (bound_key h),axis_key h,start_key h]

theorem zero_index (a : Direction) (p : Nat) : index a p 0 = p := by
  simpa using Windows.number a p 0

theorem base_inside {a : Direction} {p : Nat} (v : Inside a p 0) : p < 225 := by
  simp [Inside,row,col] at v
  omega

theorem disjoint {S T : Nat} : S &&& T = 0 ↔ ∀ x : Nat, T.testBit x = true → S.testBit x = false := by
  constructor
  · intro h x t
    have z := congrArg (fun m : Nat => m.testBit x) h
    simpa [Nat.testBit_and,t] using z
  · intro h
    apply Nat.eq_of_testBit_eq
    intro x
    cases t : T.testBit x with
    | true => simp [Nat.testBit_and,h x t]
    | false => simp [Nat.testBit_and,t]

theorem no_edge {B p : Nat} {a : Direction} {j : Int} (h : ¬ Occupied B a p j) :
    B &&& edge a p j = 0 := by
  rw [disjoint]
  intro x hx
  unfold edge at hx
  split at hx
  · rename_i t
    simp at hx
    subst x
    exact Bool.eq_false_iff.mpr fun e => h ⟨inside_iff.mp t,e⟩
  · simp at hx

theorem clear_union {B x y : Nat} : B &&& (x ||| y) = 0 ↔ B &&& x = 0 ∧ B &&& y = 0 := by
  simp only [disjoint,Nat.testBit_or,Bool.or_eq_true]
  grind

end Renju.Lower.Seg
