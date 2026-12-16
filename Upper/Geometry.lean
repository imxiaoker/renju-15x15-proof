import Renju.Lines

/-!
Coordinate semantics for the efficient predicates in Renju.Lines.

A line segment is described here by its first square and its direction.
Coordinates of every required square are tested against the two edges of
its row and column. The independent statements below do not refer to any
accelerated mask or to the proof data.
-/
namespace Renju.Geometry

inductive Direction where
  | east | south | sw | se

def Direction.dx : Direction → Int
  | .east => 1 | .south => 0 | .sw => -1 | .se => 1

def Direction.dy : Direction → Int
  | .east => 0 | .south => 1 | .sw => 1 | .se => 1

def col (a : Direction) (p : Nat) (k : Int) := Int.ofNat (p % 15) + k * a.dx
def row (a : Direction) (p : Nat) (k : Int) := Int.ofNat (p / 15) + k * a.dy

def Inside (a : Direction) (p : Nat) (k : Int) : Prop :=
  0 ≤ col a p k ∧ col a p k < 15 ∧ 0 ≤ row a p k ∧ row a p k < 15

def index (a : Direction) (p : Nat) (k : Int) : Nat :=
  (15 * row a p k + col a p k).toNat

/-- A square outside the board is never occupied. -/
def Occupied (S : Nat) (a : Direction) (p : Nat) (k : Int) : Prop :=
  Inside a p k ∧ S.testBit (index a p k) = true

/-- All five cells lie on the board and are occupied by this colour.
    One of them is the newly played stone. -/
def Five (S b : Nat) (a : Direction) (p : Nat) : Prop :=
  (∀ k : Fin 5, Occupied S a p k.val) ∧
  (∃ k : Fin 5, index a p k.val = b)

/-- A run of exactly five, allowing a run to end on the board edge. -/
def Exact (S b : Nat) (a : Direction) (p : Nat) : Prop :=
  Five S b a p ∧ ¬ Occupied S a p (-1) ∧ ¬ Occupied S a p 5

private def step (a : Direction) := (15 * a.dy + a.dx).toNat

private theorem step_pos (a : Direction) : 0 < step a := by
  cases a <;> decide

private theorem idx (a : Direction) (p k : Nat) :
    index a p k = k * step a + p := by
  have := Nat.mod_add_div p 15
  cases a <;> simp [index, row, col, step, Direction.dx, Direction.dy] <;> omega

private theorem idxBefore (a : Direction) (p : Nat) :
    index a p (-1) = p - step a := by
  have := Nat.mod_add_div p 15
  cases a <;> simp [index, row, col, step, Direction.dx, Direction.dy] <;> omega

private theorem prev_le {a : Direction} {p : Nat} (h : Inside a p (-1)) :
    step a ≤ p := by
  cases a <;> simp [Inside, row, col, step, Direction.dx, Direction.dy] at * <;> omega

private theorem validFive (a : Direction) (p : Nat) :
    (∀ k : Fin 5, Inside a p k.val) ↔ p < 225 ∧ Inside a p 4 := by
  constructor
  · intro h
    have t := h 0
    exact ⟨by simp [Inside, row, col] at t; omega, h 4⟩
  · rintro ⟨hp, h⟩ k
    cases a <;> simp [Inside, row, col, Direction.dx, Direction.dy] at h ⊢ <;> omega

/- Unfold the closed implementation at its interface. The two rfl proofs
   tie these local names to the actual checker definitions, including
   initial displacements, boundaries and direction order. -/
private def valid (a : Direction) (p : Nat) (k : Int) : Bool :=
  decide (0 ≤ col a p k ∧ col a p k < 15 ∧ 0 ≤ row a p k ∧ row a p k < 15)

private def mask (a : Direction) (k : Int) : Nat :=
  (List.range 225).foldl (fun m p => if valid a p k then m ||| bit p else m) 0

private def almost (d B : Nat) : Nat :=
  let b := B >>> d
  let c := B >>> (2*d)
  let e := B >>> (3*d)
  let f := B >>> (4*d)
  let left := B &&& b
  let right := e &&& f
  (left &&& right) ||| (c &&& ((left &&& (e ||| f)) ||| ((B ||| b) &&& right)))

private def stops (a : Direction) (B : Nat) : Nat :=
  (mask a (-1) &&& (B <<< step a)) ||| (mask a 5 &&& (B >>> (5*step a)))

private def project (d s B : Nat) : Nat :=
  without s B ||| (without s (B >>> d) <<< d) |||
    (without s (B >>> (2*d)) <<< (2*d)) ||| (without s (B >>> (3*d)) <<< (3*d)) |||
    (without s (B >>> (4*d)) <<< (4*d))

private def blackMask (a : Direction) (B : Nat) : Nat :=
  let s := mask a 4 &&& almost (step a) B
  if s == 0 then 0 else project (step a) (without s (stops a B)) B

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
private theorem black_def (B : Nat) : wins B =
    blackMask .east B ||| blackMask .south B ||| blackMask .sw B ||| blackMask .se B := by
  rfl

private def whiteMask (a : Direction) (W w : Nat) : Bool :=
  let d := step a
  let S := W ||| bit w
  let T := bit w
  (mask a 4 &&&
    (S &&& (S >>> d) &&& (S >>> (2*d)) &&& (S >>> (3*d)) &&& (S >>> (4*d))) &&&
    (T ||| (T >>> d) ||| (T >>> (2*d)) ||| (T >>> (3*d)) ||| (T >>> (4*d)))) != 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
private theorem white_def (W w : Nat) : whiteWin W w =
    (whiteMask .east W w || whiteMask .south W w ||
     whiteMask .sw W w || whiteMask .se W w) := by
  rfl

private theorem fold_bit (f : Nat → Bool) (l : List Nat) (s i : Nat) :
    (l.foldl (fun m p => if f p then m ||| bit p else m) s).testBit i = true ↔
    s.testBit i = true ∨ i ∈ l ∧ f i = true := by
  induction l generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    split <;> simp only [List.mem_cons, Nat.testBit_or, bit_test,
      decide_eq_true_eq, Bool.or_eq_true] <;> grind

private theorem mask_hit (a : Direction) (p : Nat) (k : Int) :
    (mask a k).testBit p = true ↔ p < 225 ∧ Inside a p k := by
  unfold mask
  rw [fold_bit (fun x => valid a x k)]
  simp [valid, Inside]

private def FourMissing (d B b p : Nat) : Prop :=
  (almost d B).testBit p = true ∧
    (∃ k : Fin 5, k.val * d + p = b)

private theorem stopping (a : Direction) (p B : Nat) (hp : p < 225) :
    (stops a B).testBit p = true ↔
    Occupied B a p (-1) ∨ Occupied B a p 5 := by
  have f : index a p 5 = 5 * step a + p := idx a p 5
  simp only [stops, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Bool.or_eq_true, Bool.and_eq_true, mask_hit,
    hp, true_and, decide_eq_true_eq, Occupied, idxBefore, f]
  grind only [prev_le]

private theorem through_five (B b : Nat) (a : Direction) (p : Nat) :
    Five B b a p ↔ (p < 225 ∧ Inside a p 4) ∧
      (∀ k : Fin 5, B.testBit (k.val * step a + p) = true) ∧
      (∃ k : Fin 5, k.val * step a + p = b) := by
  simp only [Five, Occupied, idx, forall_and, validFive]
  rw [and_assoc]

private theorem fin5_all (P : Nat → Prop) :
    (∀ k : Fin 5, P k.val) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4⟩
  · rintro ⟨h0,h1,h2,h3,h4⟩ k
    have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 := by omega
    grind

private theorem fin5_ex (P : Nat → Prop) :
    (∃ k : Fin 5, P k.val) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 ∨ P 4 := by
  constructor
  · rintro ⟨k,h⟩
    have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 := by omega
    grind
  · rintro (h|h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩

private theorem missing (d B b p : Nat) (hd : d > 0) (free : B.testBit b = false) :
    FourMissing d B b p ↔
    (∀ k : Fin 5, (B ||| bit b).testBit (k.val*d+p) = true) ∧
    (∃ k : Fin 5, k.val*d+p = b) := by
  unfold FourMissing
  rw [fin5_all (fun k => (B ||| bit b).testBit (k*d+p) = true),
    fin5_ex (fun k => k*d+p = b)]
  simp only [almost, Nat.testBit_or, Nat.testBit_and, bit_test, Nat.testBit_shiftRight,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Nat.zero_mul, Nat.one_mul, Nat.zero_add]
  grind only

private theorem newStops (B b p : Nat) (a : Direction)
    (through : ∃ k : Fin 5, k.val * step a + p = b) :
    (Occupied (B ||| bit b) a p (-1) ∨ Occupied (B ||| bit b) a p 5) ↔
    (Occupied B a p (-1) ∨ Occupied B a p 5) := by
  have f : index a p 5 = 5 * step a + p := idx a p 5
  rw [fin5_ex (fun j => j * step a + p = b)] at through
  simp only [Occupied, idxBefore, f, Nat.testBit_or, Bool.or_eq_true, bit_test, decide_eq_true_eq]
  have := step_pos a
  have last : b ≠ 5 * step a + p := by omega
  have before : Inside a p (-1) → b ≠ p - step a := by
    intro bound
    have := prev_le bound
    omega
  grind only

private theorem shifted_hole (s B j b : Nat) :
    ((without s (B >>> j)) <<< j).testBit b = true ↔
    B.testBit b = false ∧ ∃ p, s.testBit p = true ∧ j + p = b := by
  simp only [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, without_test,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨ge,h,t⟩
    rw [Nat.add_sub_of_le ge] at t
    exact ⟨t, b-j, h, Nat.add_sub_of_le ge⟩
  · rintro ⟨t,p,h,rfl⟩
    rw [Nat.add_sub_cancel_left]
    exact ⟨by omega,h,t⟩

private theorem projected_hit (d s B b : Nat) :
    (project d s B).testBit b = true ↔
    B.testBit b = false ∧ ∃ p, s.testBit p = true ∧
      ∃ k : Fin 5, k.val*d+p = b := by
  have e := shifted_hole s B 0 b
  rw [Nat.shiftLeft_zero, Nat.shiftRight_zero] at e
  have h (p : Nat) := fin5_ex (fun k => k*d+p = b)
  simp only [project, Nat.testBit_or, Bool.or_eq_true, e, shifted_hole, h, Nat.zero_mul,
    Nat.one_mul, and_or_left, exists_or, or_assoc]

private theorem expandBlack (a : Direction) (B b : Nat) :
    (blackMask a B).testBit b = true ↔ B.testBit b = false ∧
      ∃ p, ((mask a 4 &&& almost (step a) B).testBit p = true ∧
       ¬(stops a B).testBit p = true) ∧ ∃ k : Fin 5, k.val*step a+p = b := by
  simp only [blackMask]
  split
  · rename_i h
    simp only [beq_iff_eq] at h
    simp [h]
  · rw [projected_hit]
    simp only [without_test, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true]

private theorem black_iff (a : Direction) (B b : Nat) :
    (blackMask a B).testBit b = true ↔
    B.testBit b = false ∧ ∃ p, Exact (B ||| bit b) b a p := by
  rw [expandBlack]
  apply and_congr_right
  intro free
  apply exists_congr
  intro p
  rw [Nat.testBit_and, Bool.and_eq_true, mask_hit, Exact, through_five, ← not_or]
  have m := missing (step a) B b p (step_pos a) free
  unfold FourMissing at m
  constructor
  · rintro ⟨⟨⟨⟨hp,v⟩,t⟩,stop⟩,through⟩
    refine ⟨⟨⟨hp,v⟩,m.mp ⟨t,through⟩⟩,?_⟩
    rw [newStops B b p a through, ← stopping a p B hp]
    exact stop
  · rintro ⟨⟨⟨hp,v⟩,t,through⟩,stop⟩
    rw [newStops B b p a through, ← stopping a p B hp] at stop
    exact ⟨⟨⟨⟨hp,v⟩,(m.mpr ⟨t,through⟩).1⟩,stop⟩,through⟩

private theorem nonzero_iff (n : Nat) : n ≠ 0 ↔ ∃ p, n.testBit p = true := by
  constructor
  · intro h; exact ⟨n.log2,Nat.testBit_log2 h⟩
  · rintro ⟨p,h⟩ e
    simp [e] at h

private theorem white_iff (a : Direction) (W w : Nat) :
    whiteMask a W w = true ↔ ∃ p, Five (W ||| bit w) w a p := by
  simp only [whiteMask, bne_iff_ne, nonzero_iff]
  apply exists_congr
  intro p
  rw [through_five, fin5_all (fun k => (W ||| bit w).testBit (k*step a+p) = true),
    fin5_ex (fun k => k*step a+p = w)]
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, bit_test,
    decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.zero_mul, Nat.one_mul,
    Nat.zero_add, mask_hit, and_assoc, or_assoc, eq_comm (a := w)]

private theorem directions (P : Direction → Prop) :
    (∃ a, P a) ↔ P .east ∨ P .south ∨ P .sw ∨ P .se := by
  constructor
  · rintro ⟨a,h⟩
    cases a <;> simp [h]
  · rintro (h|h|h|h)
    · exact ⟨.east,h⟩
    · exact ⟨.south,h⟩
    · exact ⟨.sw,h⟩
    · exact ⟨.se,h⟩

/-- The actual bitset used by the checker identifies exactly the non-Black
    points that would complete a contiguous run of length exactly five. -/
theorem wins_iff (B b : Nat) :
    (wins B).testBit b = true ↔
      B.testBit b = false ∧ ∃ a p, Exact (B ||| bit b) b a p := by
  rw [black_def, directions]
  simp only [Nat.testBit_or, Bool.or_eq_true, black_iff, and_or_left, or_assoc]

/-- A White move wins precisely when it is in a contiguous five of White
    (possibly part of an overline). This is the predicate in the game rules. -/
theorem whiteWin_iff (W w : Nat) :
    whiteWin W w = true ↔ ∃ a p, Five (W ||| bit w) w a p := by
  rw [white_def, directions]
  simp only [Bool.or_eq_true, white_iff, or_assoc]

end Renju.Geometry
