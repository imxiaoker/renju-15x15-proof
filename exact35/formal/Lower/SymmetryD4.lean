import Lower.SymmetryAxes

/-!
The orientation byte of marker 250 selects a transpose, a file reflection,
and a rank reflection in this order. Their composition is applied once per
stone, using a table of one-bit masks. The proof derives the table contents
from the coordinate maps and the rules for the three generating reflections.
-/
namespace Renju.Lower.D4

private def choose (r : Reflection) (enabled : Bool) (i : Nat) :=
  if enabled then act r i else i

@[simp] private theorem choose_twice (r : Reflection) (enabled : Bool) (i : Nat) :
    choose r enabled (choose r enabled i) = i := by
  cases enabled <;> simp [choose]

@[simp] private theorem choose_lt (r : Reflection) (enabled : Bool) (i : Nat) :
    choose r enabled i < 225 ↔ i < 225 := by
  cases enabled <;> simp [choose]

private def compose (t i : Nat) : Nat :=
  choose .ranks (t.testBit 1)
    (choose .files (t.testBit 0) (choose .diagonal (t.testBit 2) i))

/-- Coordinate convention of the proof stream. A byte outside 0 to 7
acts as the identity here. The stream parser can reject invalid bytes. -/
def point (t i : Nat) : Nat := if t < 8 then compose t i else i

def inverse (t i : Nat) : Nat :=
  if t < 8 then
    choose .diagonal (t.testBit 2)
      (choose .files (t.testBit 0) (choose .ranks (t.testBit 1) i))
  else i

@[simp] theorem inverse_point (t i : Nat) : inverse t (point t i) = i := by
  by_cases h : t < 8 <;> simp [inverse,point,compose,h]

@[simp] theorem point_inverse (t i : Nat) : point t (inverse t i) = i := by
  by_cases h : t < 8 <;> simp [inverse,point,compose,h]

@[simp] theorem point_lt (t i : Nat) : point t i < 225 ↔ i < 225 := by
  by_cases h : t < 8 <;> simp [point,compose,h]

@[simp] theorem point_eq (t i j : Nat) : point t i = point t j ↔ i = j :=
  ⟨fun h => by simpa using congrArg (inverse t) h,fun h => congrArg _ h⟩

/-- Explicit row and column form for comparison with the certificate format. -/
theorem coordinates {t i : Nat} (ht : t < 8) (hi : i < 225) :
    point t i =
      let x := if t.testBit 2 then i/15 else i%15
      let y := if t.testBit 2 then i%15 else i/15
      15 * (if t.testBit 1 then 14-y else y) + (if t.testBit 0 then 14-x else x) := by
  have h1 : (15 * (i%15) + (14 - i/15))/15 = i%15 := by omega
  have h2 : i/15%15 = i/15 := by omega
  have h3 : (15 * (i%15) + i/15)/15 = i%15 := by omega
  cases a : t.testBit 2 <;> cases b : t.testBit 0 <;> cases c : t.testBit 1 <;>
    simp [point,ht,compose,choose,act,hi,a,b,c,reflect,h1,h2,h3] <;> (try split) <;> omega

private def masks (f : Nat → Nat) : Array Nat :=
  (Array.range 225).map fun i => bit (f i)

private def tables : Array (Array Nat) :=
  (Array.range 8).map fun t => masks (point t)

/-- Fuel is a bound on bit width. Each step removes the highest set bit. -/
private def scan (table : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k+1, s, acc =>
    if s == 0 then acc else
    let i := s.log2
    scan table k (s ^^^ bit i) (acc ||| table[i]?.getD 0)

/-- Transformed board. The hot path visits only occupied squares. -/
def reorient (t B : Nat) : Nat :=
  if t < 8 then scan (tables[t]?.getD #[]) 225 B 0 else B

private theorem smaller {k s : Nat} (nz : s ≠ 0) (h : s < 2^(k+1)) :
    s ^^^ bit s.log2 < 2^k := by
  have le := (Nat.log2_lt nz).mpr h
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases eq : s.log2 = i
  · subst i
    simp [Nat.testBit_xor,Nat.testBit_log2 nz]
  · have absent : s.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [Nat.testBit_xor,eq,absent]

private theorem scan_bit {f : Nat → Nat} (inj : ∀ i j, f i = f j ↔ i = j)
    (k : Nat) {s : Nat} (width : s < 2^k) (hk : k ≤ 225) (acc i : Nat) :
    (scan (masks f) k s acc).testBit (f i) = (s.testBit i || acc.testBit (f i)) := by
  induction k generalizing s acc with
  | zero =>
    have z : s = 0 := by simp at width; exact width
    simp [scan,z]
  | succ k ih =>
    by_cases z : s = 0
    · simp [scan,z]
    have hi : s.log2 < 225 := Nat.lt_of_lt_of_le ((Nat.log2_lt z).mpr width) hk
    have at_i : (masks f)[s.log2]?.getD 0 = bit (f s.log2) := by simp [masks,hi]
    simp only [scan,beq_iff_eq,z,ite_false,at_i]
    rw [ih (smaller z width) (by omega),Nat.testBit_xor,Nat.testBit_or]
    by_cases eq : s.log2 = i
    · subst i
      simp [Nat.testBit_log2 z]
    · simp [inj,eq]

theorem reorient_bit (t : Nat) {B : Nat} (hb : B < 2^225) (i : Nat) :
    (reorient t B).testBit (point t i) = B.testBit i := by
  by_cases ht : t < 8
  · have get : tables[t]?.getD #[] = masks (point t) := by simp [tables,ht]
    simp only [reorient,ite_eq_left ht,get,scan_bit (point_eq t) _ hb (Nat.le_refl 225),
      Nat.zero_testBit,Bool.or_false]
  · simp [reorient,point,ht]

theorem width (t : Nat) {B : Nat} (hb : B < 2^225) : reorient t B < 2^225 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  have big : 225 ≤ inverse t i := by
    apply Nat.le_of_not_lt
    intro h
    have h' := (point_lt t _).mpr h
    rw [point_inverse] at h'
    omega
  have bit := reorient_bit t hb (inverse t i)
  rw [point_inverse] at bit
  rw [bit]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) big))

/- The intermediate boards occur only in the proof. -/
private def stage (r : Reflection) (enabled : Bool) (B : Nat) :=
  if enabled then scan (masks (act r)) 225 B 0 else B

private theorem stage_bit (r : Reflection) (enabled : Bool) {B : Nat} (hb : B < 2^225)
    (i : Nat) : (stage r enabled B).testBit (choose r enabled i) = B.testBit i := by
  have inj : ∀ j k, act r j = act r k ↔ j = k := fun _ _ => act_eq
  cases enabled
  · rfl
  · simp only [stage,choose,ite_true,scan_bit inj _ hb (Nat.le_refl 225),
      Nat.zero_testBit,Bool.or_false]

private theorem relation (r : Reflection) {B : Nat} (hb : B < 2^225) :
    Reflected r B (stage r true B) := fun i => (stage_bit r true hb i).symm

private theorem stage_width (r : Reflection) (enabled : Bool) {B : Nat} (hb : B < 2^225) :
    stage r enabled B < 2^225 := by
  cases enabled
  · exact hb
  · exact (relation r hb).width hb

private theorem stage_holds (r : Reflection) (enabled : Bool) {k B W : Nat}
    (hb : B < 2^225) (hw : W < 2^225) :
    Holds k B W ↔ Holds k (stage r enabled B) (stage r enabled W) := by
  cases enabled
  · exact Iff.rfl
  · exact (relation r hb).holds_iff (relation r hw) hb (stage_width r true hb) k

private theorem reorient_stages {t B : Nat} (ht : t < 8) (hb : B < 2^225) :
    reorient t B = stage .ranks (t.testBit 1)
      (stage .files (t.testBit 0) (stage .diagonal (t.testBit 2) B)) := by
  have hd := stage_width .diagonal (t.testBit 2) hb
  have hf := stage_width .files (t.testBit 0) hd
  apply Nat.eq_of_testBit_eq
  intro i
  generalize hi : inverse t i = j
  have back : point t j = i := by rw [← hi,point_inverse]
  rw [← back,reorient_bit t hb]
  unfold point
  rw [ite_eq_left ht,compose, stage_bit _ _ hf, stage_bit _ _ hd, stage_bit _ _ hb]

/-- A rank-zero continuation can be consumed in any orientation.
The horizon is unchanged. -/
theorem holds_iff (t : Nat) {k B W : Nat} (hb : B < 2^225) (hw : W < 2^225) :
    Holds k B W ↔ Holds k (reorient t B) (reorient t W) := by
  by_cases ht : t < 8
  · have bd := stage_width .diagonal (t.testBit 2) hb
    have wd := stage_width .diagonal (t.testBit 2) hw
    have bf := stage_width .files (t.testBit 0) bd
    have wf := stage_width .files (t.testBit 0) wd
    rw [reorient_stages ht hb,reorient_stages ht hw]
    exact (stage_holds .diagonal (t.testBit 2) hb hw).trans
      ((stage_holds .files (t.testBit 0) bd wd).trans
        (stage_holds .ranks (t.testBit 1) bf wf))
  · simp [reorient,ht]

end Renju.Lower.D4
