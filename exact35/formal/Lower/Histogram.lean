import Lower.Span

namespace Renju.Lower.Seg

def stones (B : Nat) (l : List Nat) := (l.filter (fun x => B.testBit x)).length
def weight (B i : Nat) := stones B (segment (axis i) (i%225))

theorem weight_key {a : Geometry.Direction} {p : Nat} (h : p < 225) (B : Nat) :
    weight B (key a p) = stones B (segment a p) := by
  rw [weight,axis_key h,start_key h]

theorem add_stone {l : List Nat} {B b : Nat} (nd : l.Nodup) (v : B.testBit b = false) :
    stones (B ||| bit b) l = stones B l + if b ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [stones]
  | cons x l ih =>
    rw [List.nodup_cons] at nd
    have t := ih nd.2
    by_cases e : b = x
    · subst x
      simp [stones,nd.1] at t
      simp [stones,Nat.testBit_or,v,t]
    cases m : B.testBit x <;>
      simp [stones,Nat.testBit_or,e,m] at t ⊢ <;> omega

theorem extra_stone {l : List Nat} (nd : l.Nodup) (B b : Nat) :
    stones (B ||| bit b) l ≤ stones B l + if b ∈ l then 1 else 0 := by
  cases h : B.testBit b with
  | false => exact Nat.le_of_eq (add_stone nd h)
  | true =>
    have e : B ||| bit b = B := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : b = i
      · subst i; simp [Nat.testBit_or,h]
      · simp [Nat.testBit_or,hi]
    rw [e]; omega

theorem grow {i b B : Nat} (hi : i < 900) (v : B.testBit b = false) :
    weight (B ||| bit b) i =
      weight B i + if (line i).cells.testBit b then 1 else 0 := by
  simp only [weight, add_stone (uniq _ _) v,get hi,make,marked]

theorem place_weight {i : Nat} (hi : i < 900) (B : Nat) (xs : List Nat) :
    weight (place B xs) i ≤ weight B i + hits (line i).cells xs := by
  induction xs with
  | nil => simp [place,hits]
  | cons x xs ih =>
    rw [place,hits_add]
    have t := extra_stone (uniq (axis i) (i%225)) (place B xs) x
    simp only [get hi,make,marked,weight] at ih ⊢
    omega

def collect (f : Nat → Bool) : Nat := mark ((List.range 900).filter f)

theorem collect_iff {f : Nat → Bool} {i : Nat} (hi : i < 900) :
    (collect f).testBit i = true ↔ f i = true := by simp [collect,hi]

@[inline] def grid (f : Nat → Nat) (b : Nat) := ((Array.range 225).map f)[b]?.getD 0

theorem grid_get (f : Nat → Nat) {b : Nat} (hb : b < 225) : grid f b = f b := by
  simp [grid,hb]

def memberAt (b i : Nat) := (line i).cells.testBit b
def touched (b : Nat) := grid (fun x => collect (memberAt x)) b

theorem touched_bit {i b : Nat} (hi : i < 900) (hb : b < 225) :
    (touched b).testBit i = (line i).cells.testBit b := by
  unfold touched
  rw [grid_get _ hb]
  exact Bool.eq_iff_iff.mpr (collect_iff (f := memberAt b) hi)

/-- The five disjoint buckets hold the intervals still open to one colour,
according to the number of that colour's stones already in each interval. -/
structure Hist where
  z : Nat
  o : Nat
  t : Nat
  h : Nat
  f : Nat
  deriving Inhabited

def Hist.get (s : Hist) (n : Nat) : Nat :=
  match n with
  | 0 => s.z | 1 => s.o | 2 => s.t | 3 => s.h | _ => s.f

def Hist.Good (s : Hist) (B W : Nat) : Prop :=
  ∀ i, i < 900 → ∀ j, j ≤ 4 →
    ((s.get j).testBit i = true ↔
      (line i).valid = true ∧ W &&& (line i).cells = 0 ∧ weight B i = j)

def buckets (f : Nat → Nat → Bool) : Hist :=
  ⟨collect (f 0),collect (f 1),collect (f 2),collect (f 3),collect (f 4)⟩

theorem bucket_bit (f : Nat → Nat → Bool) {i j : Nat} (hi : i < 900) (hj : j ≤ 4) :
    ((buckets f).get j).testBit i = true ↔ f j i = true := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> simp only [buckets,Hist.get,collect_iff hi]

def start (B W : Nat) : Hist :=
  buckets fun k i => (line i).valid && W &&& (line i).cells == 0 && weight B i == k

theorem start_good (B W : Nat) : (start B W).Good B W := by
  intro i hi j hj
  rw [start,bucket_bit _ hi hj]
  simp only [Bool.and_eq_true,beq_iff_eq,and_assoc]

@[inline] def advance (old high drop hit : Nat) :=
  (without high drop) ||| (old &&& hit)

def Hist.next (s : Hist) (set block : Nat) : Hist :=
  let drop := set ||| block
  let hit := without set block
  ⟨without s.z drop, advance s.z s.o drop hit, advance s.o s.t drop hit,
    advance s.t s.h drop hit, advance s.h s.f drop hit⟩

theorem not_blocked {W w m : Nat} :
    (W ||| bit w) &&& m = 0 ↔ W &&& m = 0 ∧ m.testBit w = false := by
  simp only [disjoint,Nat.testBit_or,Bool.or_eq_false_iff,bit_test,decide_eq_false_iff_not]
  grind

theorem Hist.good_next {s : Hist} {B W b w : Nat} (ok : s.Good B W)
    (vb : b < 225) (vw : w < 225) (v : B.testBit b = false) :
    (s.next (touched b) (touched w)).Good (B ||| bit b) (W ||| bit w) := by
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
      touched_bit hi vb,touched_bit hi vw,grow hi v,not_blocked,z,o,t,h,f] <;>
    grind

end Renju.Lower.Seg
