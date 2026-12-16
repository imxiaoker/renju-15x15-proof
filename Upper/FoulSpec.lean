import Upper.Exact

/-!
# Coordinate specification of the forbidden Black moves

A set of cells is a predicate. A pattern describes a geometric target and
the cells which must be free of Black or White. Four and three occurrences
are identified by their *occupied stones*, not by the target segment, choice
of completion, or direction alone.

The declaration `Foul` below has its own well-founded recursion on the
number of board cells without a Black stone. Its specification has no
bit tricks for finding a missing point, no tables and no search strategy.
The bridge to the executable rule is `foul_iff`.
-/
namespace Renju.FoulSpec
open Geometry

abbrev Cells := Nat → Prop

/-- Interpret a position's finite-set representation. -/
def stones (M : Nat) : Cells := fun i => M.testBit i = true

/-- A coordinate set for cell k on the axis. The segment begins j
steps before the newly played stone b. An off-board cell gives the empty set. -/
def point (b : Nat) (a : Direction) (j : Nat) (k : Int) : Cells :=
  fun i => Inside a b (k - j) ∧ index a b (k - j) = i

def five (p : Int → Cells) : Cells :=
  fun i => p 0 i ∨ p 1 i ∨ p 2 i ∨ p 3 i ∨ p 4 i

def six (p : Int → Cells) : Cells := fun i => five p i ∨ p 5 i

structure Pattern where
  core : Cells
  noBlack : Cells
  noWhite : Cells

def toFive (p : Int → Cells) : Pattern :=
  ⟨five p, fun i => p (-1) i ∨ p 5 i, five p⟩

/-- The four middle cells of a length-six interval. Either end must
give an exact five, so there may be no Black stone one step beyond
either end. Both endpoints themselves must be empty. -/
def toStraight (p : Int → Cells) : Pattern :=
  ⟨fun i => p 1 i ∨ p 2 i ∨ p 3 i ∨ p 4 i,
   fun i => p (-1) i ∨ p 0 i ∨ p 5 i ∨ p 6 i, six p⟩

def FiveTarget (b : Nat) (t : Pattern) : Prop :=
  ∃ a : Direction, ∃ j : Nat, j < 5 ∧ Inside a b (0 - (j : Int)) ∧ Inside a b (4 - (j : Int)) ∧
    t = toFive (point b a j)

def StraightTarget (b : Nat) (t : Pattern) : Prop :=
  ∃ a : Direction, ∃ j : Nat, 0 < j ∧ j < 5 ∧
    Inside a b (0 - (j : Int)) ∧ Inside a b (5 - (j : Int)) ∧ t = toStraight (point b a j)

def Overline (B b : Nat) : Prop :=
  ∃ a : Direction, ∃ j : Nat, j < 6 ∧ Inside a b (0 - (j : Int)) ∧ Inside a b (5 - (j : Int)) ∧
    ∀ i, six (point b a j) i → stones B i

def Win (B b : Nat) : Prop := ∃ a p, Exact B b a p

/-- The target is missing exactly q. S is the set of the existing
Black stones of the formation. -/
def Fits (B W : Nat) (t : Pattern) (q : Nat) (S : Cells) : Prop :=
  (∀ i, (t.core i ∧ ¬stones B i) ↔ i = q) ∧
  (∀ i, t.noBlack i → ¬stones B i) ∧
  (∀ i, t.noWhite i → ¬stones W i) ∧
  S = (fun i => t.core i ∧ stones B i)

def Formation (B W : Nat) (family : Pattern → Prop)
    (extension : Nat → Prop) (S : Cells) : Prop :=
  ∃ t q, family t ∧ Fits B W t q S ∧ extension q

def Double (P : Cells → Prop) : Prop :=
  ∃ S T, S ≠ T ∧ P S ∧ P T

def Fresh (B q : Nat) : Prop := q < 225 ∧ ¬stones B q

private def unfilled (B : Nat) : List Nat :=
  (List.range 225).filter (fun q => !B.testBit q)

private theorem fewer {B q : Nat} (h : Fresh B q) :
    (unfilled (B ||| bit q)).length < (unfilled B).length := by
  have eq : unfilled (B ||| bit q) = (unfilled B).filter (fun i => !(q == i)) := by
    simp only [unfilled, List.filter_filter]
    apply congrArg (fun f => List.filter f (List.range 225))
    funext i
    by_cases hi : q = i <;> simp [Nat.testBit_or,hi]
  rw [eq]
  have sl : ((unfilled B).filter (fun i => !(q == i))).Sublist (unfilled B) :=
    List.filter_sublist
  apply Nat.lt_of_le_of_ne sl.length_le
  intro same
  have mem : q ∈ unfilled B := by simpa [unfilled,Fresh,stones] using h
  rw [← sl.eq_of_length same] at mem
  simp at mem

/-- Recursive Renju prohibition. An extension of a three must not itself
win, and must be legal even after recursively checking new apparent threes.
All hypothetical moves increase the number of Black stones. -/
def Foul (B W b : Nat) : Prop :=
  ¬Win B b ∧
    (Overline B b ∨
     Double (Formation B W (FiveTarget b) (fun _ => True)) ∨
     Double (Formation B W (StraightTarget b) (fun q =>
       ∃ _h : Fresh B q,
         ¬Win (B ||| bit q) q ∧ ¬Foul (B ||| bit q) W q)))
termination_by (unfilled B).length
decreasing_by apply fewer; assumption

open Forbidden

/-! ### Contents of the local geometry

The three lists below are the projections of a single loop. A generic
membership proof records which cells were present at each iteration.
-/
private def pad (b : Nat) (dx dy k : Int) : Nat :=
  let x := (b % 15 : Nat) + k * dx
  let y := (b / 15 : Nat) + k * dy
  if 0 ≤ x ∧ x < 15 ∧ 0 ≤ y ∧ y < 15 then bit (15 * y.toNat + x.toNat) else 0

private def v5 (p : Int → Nat) : Nat := p 0 ||| p 1 ||| p 2 ||| p 3 ||| p 4
private def v6 (p : Int → Nat) : Nat := v5 p ||| p 5
private def fourBand (p : Int → Nat) : Band :=
  ⟨v5 p,p (-1) ||| p 5,v5 p⟩
private def threeBand (p : Int → Nat) : Band :=
  ⟨p 1 ||| p 2 ||| p 3 ||| p 4,p (-1) ||| p 0 ||| p 5 ||| p 6,v6 p⟩

private abbrev State := List Band × List Nat × List Band

private def update (b : Nat) (dx dy : Int) (j : Nat) (s : State) :
    Id (ForInStep State) :=
  let p := fun k : Int => pad b dx dy (k-j)
  if p 0 != 0 && p 4 != 0 then
    let more := fun fs : List Band =>
      if p 5 != 0 then
        let ss := v6 p :: s.2.1
        if 0 < j && j < 5 then ForInStep.yield (fs,ss,threeBand p :: s.2.2)
        else ForInStep.yield (fs,ss,s.2.2)
      else ForInStep.yield (fs,s.2)
    if j < 5 then more (fourBand p :: s.1) else more s.1
  else ForInStep.yield s

private def series (b : Nat) (d : Int × Int) (s : State) : Id (ForInStep State) :=
  match d with
  | (dx,dy) => do
    let r ← forIn [:6] s (update b dx dy)
    pure (.yield r)

private def dirs : List (Int × Int) := [(1,0),(0,1),(1,1),(-1,1)]

private inductive Item where
  | four (r : Band)
  | six (s : Nat)
  | three (r : Band)

private def contains (u : Item) (l : State) : Prop :=
  match u with
  | .four r => r ∈ l.1
  | .six m => m ∈ l.2.1
  | .three r => r ∈ l.2.2

private def extract (g : Local) : State := (g.fives,g.sixes,g.straights)

private theorem local_def (b : Nat) :
    extract (localGeometry b) = (forIn dirs ([],[],[]) (series b)).run := by
  rfl

private theorem on_board {b : Nat} (hb : b < 225) :
    geometry b = localGeometry b := by
  change (((Array.range 225).map localGeometry)[b]?).getD default = _
  simp [hb]

private theorem accumulated {α : Type}
    (f : α → State → Id (ForInStep State)) (P : α → Prop) (u : Item)
    (step : ∀ a s, ∃ t : State, f a s = ForInStep.yield t ∧
      (contains u t ↔ contains u s ∨ P a)) (xs : List α) (s : State) :
    contains u (forIn xs s f).run ↔ contains u s ∨ ∃ a ∈ xs, P a := by
  induction xs generalizing s with
  | nil => simp [List.forIn_nil]
  | cons a xs ih =>
    obtain ⟨t,ht,mem⟩ := step a s
    rw [List.forIn_cons, ht]
    change contains u (forIn xs t f).run ↔ _
    rw [ih, mem]
    simp [or_assoc]

private def records (b : Nat) (u : Item) (dx dy : Int) (j : Nat) : Prop :=
  let p := fun k : Int => pad b dx dy (k-j)
  p 0 ≠ 0 ∧ p 4 ≠ 0 ∧
    match u with
    | .four r => j < 5 ∧ r = fourBand p
    | .six s => p 5 ≠ 0 ∧ s = v6 p
    | .three r => p 5 ≠ 0 ∧ 0 < j ∧ j < 5 ∧ r = threeBand p

private theorem update_mem (b : Nat) (u : Item) (dx dy : Int) (j : Nat) (s : State) :
    ∃ t : State, update b dx dy j s = ForInStep.yield t ∧
      (contains u t ↔ contains u s ∨ records b u dx dy j) := by
  simp only [update, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  repeat' split
  all_goals
    refine ⟨_,rfl,?_⟩
    cases u <;> simp only [contains, records, List.mem_cons] <;> grind only

private theorem series_mem (b : Nat) (u : Item) (d : Int × Int) (s : State) :
    ∃ t : State, series b d s = ForInStep.yield t ∧
      (contains u t ↔ contains u s ∨ ∃ j < 6, records b u d.1 d.2 j) := by
  rcases d with ⟨x,y⟩
  change ∃ t : State, ForInStep.yield (forIn [:6] s (update b x y)).run = ForInStep.yield t ∧ _
  refine ⟨_, rfl, ?_⟩
  rw [Std.Legacy.Range.forIn_eq_forIn_range', accumulated _ _ u (update_mem b u x y)]
  apply or_congr_right
  change (∃ j ∈ List.range' 0 6, records b u x y j) ↔ ∃ j < 6, records b u x y j
  simp [List.mem_range']

private theorem recorded {b : Nat} (hb : b < 225) (u : Item) :
    contains u (extract (geometry b)) ↔ ∃ a : Direction, ∃ j < 6, records b u a.dx a.dy j := by
  rw [on_board hb,local_def, accumulated _ _ u (series_mem b u)]
  have nil : ¬contains u ([],[],[]) := by cases u <;> simp [contains]
  simp only [nil, false_or, dirs, List.mem_cons]
  constructor
  · rintro ⟨d,hd,j,hj⟩
    rcases hd with (rfl|rfl|rfl|rfl|e)
    · exact ⟨.east,j,hj⟩
    · exact ⟨.south,j,hj⟩
    · exact ⟨.se,j,hj⟩
    · exact ⟨.sw,j,hj⟩
    · contradiction
  · rintro ⟨a,j,hj⟩
    refine ⟨(a.dx,a.dy),?_,j,hj⟩
    cases a <;> simp [Direction.dx,Direction.dy]

private def path (b : Nat) (a : Direction) (j : Nat) (k : Int) : Nat :=
  pad b a.dx a.dy (k-j)

private theorem path_zero (b : Nat) (a : Direction) (j : Nat) (k : Int) :
    path b a j k ≠ 0 ↔ Inside a b (k-j) := by
  dsimp only [path, pad]
  split
  case isTrue h =>
    refine ⟨fun _ => h, fun _ => ?_⟩
    simp [bit, Nat.shiftLeft_eq]
  case isFalse h => exact ⟨fun z => (z rfl).elim, fun t => (h t).elim⟩

private theorem path_eq (b : Nat) (a : Direction) (j : Nat) (k : Int) :
    stones (path b a j k) = point b a j k := by
  funext i
  apply propext
  dsimp only [path, pad]
  split
  case isTrue h =>
    change stones (bit (15*(row a b (k-j)).toNat + (col a b (k-j)).toNat)) i ↔ _
    have h' : Inside a b (k-j) := h
    simp only [point,stones,bit_test,decide_eq_true_eq,h',true_and]
    unfold Inside at h'
    unfold index
    omega
  case isFalse h =>
    have h' : ¬Inside a b (k-j) := h
    simp [point, stones,h']

private theorem middle {a : Direction} {b j : Nat}
    (f : Inside a b (0 - (j : Int))) (l : Inside a b (5 - (j : Int))) :
    Inside a b (4 - (j : Int)) := by
  cases a <;> simp [Inside,row,col,Direction.dx,Direction.dy] at f l ⊢ <;> omega

private def pattern (t : Band) : Pattern := ⟨stones t.core,stones t.noBlack,stones t.noWhite⟩

private theorem v6_set (b : Nat) (a : Direction) (j : Nat) :
    stones (v6 (path b a j)) = six (point b a j) := by
  funext i
  have h (k : Int) : (path b a j k).testBit i = true ↔ point b a j k i :=
    iff_of_eq (congrFun (path_eq b a j k) i)
  simp only [v6,v5,stones, Nat.testBit_or,Bool.or_eq_true,h,six,five,or_assoc]

private theorem four_set (b : Nat) (a : Direction) (j : Nat) :
    pattern (fourBand (path b a j)) = toFive (point b a j) := by
  unfold pattern fourBand toFive
  congr 1 <;> funext i <;> apply propext <;>
    have h (k : Int) : (path b a j k).testBit i = true ↔ point b a j k i :=
      iff_of_eq (congrFun (path_eq b a j k) i)
  all_goals simp only [v5,stones,Nat.testBit_or,Bool.or_eq_true,h,five,or_assoc]

private theorem three_set (b : Nat) (a : Direction) (j : Nat) :
    pattern (threeBand (path b a j)) = toStraight (point b a j) := by
  unfold pattern threeBand toStraight
  rw [v6_set]
  congr 1 <;> funext i <;> apply propext <;>
    have h (k : Int) : (path b a j k).testBit i = true ↔ point b a j k i :=
      iff_of_eq (congrFun (path_eq b a j k) i)
  all_goals simp only [stones,Nat.testBit_or,Bool.or_eq_true,h,or_assoc]

private theorem five_repr {b : Nat} (hb : b < 225) (t : Pattern) :
    FiveTarget b t ↔ ∃ r ∈ (geometry b).fives, t = pattern r := by
  have rows (r : Band) : r ∈ (geometry b).fives ↔
      ∃ a : Direction, ∃ j < 6, path b a j 0 ≠ 0 ∧ path b a j 4 ≠ 0 ∧
        j < 5 ∧ r = fourBand (path b a j) := recorded hb (.four r)
  simp only [rows,path_zero]
  constructor
  · rintro ⟨a,j,hj,f,l,rfl⟩
    exact ⟨_,⟨a,j,by omega,f,l,hj,rfl⟩,(four_set b a j).symm⟩
  · rintro ⟨r,⟨a,j,_,f,l,hj,rfl⟩,rfl⟩
    exact ⟨a,j,hj,f,l,four_set b a j⟩

private theorem three_repr {b : Nat} (hb : b < 225) (t : Pattern) :
    StraightTarget b t ↔ ∃ r ∈ (geometry b).straights, t = pattern r := by
  have rows (r : Band) : r ∈ (geometry b).straights ↔
      ∃ a : Direction, ∃ j < 6, path b a j 0 ≠ 0 ∧ path b a j 4 ≠ 0 ∧
        path b a j 5 ≠ 0 ∧ 0 < j ∧ j < 5 ∧ r = threeBand (path b a j) :=
    recorded hb (.three r)
  simp only [rows,path_zero]
  constructor
  · rintro ⟨a,j,hj,lt,f,l,rfl⟩
    exact ⟨_,⟨a,j,by omega,f,middle f l,l,hj,lt,rfl⟩,(three_set b a j).symm⟩
  · rintro ⟨r,⟨a,j,_,f,_,l,hj,lt,rfl⟩,rfl⟩
    exact ⟨a,j,hj,lt,f,l,three_set b a j⟩

private theorem cover_iff {B s : Nat} : B &&& s = s ↔ ∀ i, stones s i → stones B i := by
  constructor
  · intro eq i hi
    have h := congrArg (fun n : Nat => n.testBit i) eq
    unfold stones at *
    simpa [hi] using h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    cases hs : s.testBit i with
    | false => simp [hs]
    | true => have hi : B.testBit i = true := h _ hs; simp [hs, hi]

theorem long_iff (B b : Nat) (hb : b < 225) : long B b = true ↔ Overline B b := by
  have rows (r : Nat) : r ∈ (geometry b).sixes ↔
      ∃ a : Direction, ∃ j < 6, path b a j 0 ≠ 0 ∧ path b a j 4 ≠ 0 ∧
        path b a j 5 ≠ 0 ∧ r = v6 (path b a j) := recorded hb (.six r)
  simp only [long,List.any_eq_true,rows,path_zero,beq_iff_eq,cover_iff]
  constructor
  · rintro ⟨r,⟨a,j,hj,f,_,l,rfl⟩,h⟩
    rw [v6_set] at h
    exact ⟨a,j,hj,f,l,h⟩
  · rintro ⟨a,j,hj,f,l,h⟩
    rw [← v6_set] at h
    exact ⟨_,⟨a,j,hj,f,middle f l,l,rfl⟩,h⟩

/-! ### A unique gap and distinct occurrences -/

private theorem oneBit {m : Nat} :
    m ≠ 0 ∧ m &&& (m-1) = 0 ↔ ∃ i, m = bit i := by
  constructor
  · rintro ⟨nz,eq⟩
    refine ⟨m.log2,?_⟩
    simp only [bit,Nat.shiftLeft_eq,Nat.one_mul]
    have lo := Nat.log2_self_le nz
    by_cases e : m = 2^m.log2
    · exact e
    have nz' : m - 1 ≠ 0 := by have := Nat.two_pow_pos m.log2; omega
    have top : (m-1).log2 = m.log2 := by
      have := Nat.lt_log2_self (n:=m)
      rw [Nat.log2_eq_iff nz']
      omega
    have h := Nat.testBit_log2 nz'
    rw [top] at h
    have y := congrArg (fun v : Nat => v.testBit m.log2) eq
    simp [Nat.testBit_log2 nz,h] at y
  · rintro ⟨i,rfl⟩
    simp [bit,Nat.shiftLeft_eq,Nat.and_two_pow_sub_one_eq_mod]

private theorem erase_iff {B s : Nat} :
    B &&& s = 0 ↔ ∀ i, stones s i → ¬stones B i := by
  unfold stones
  constructor
  · intro eq i hi hb
    have e := congrArg (fun n : Nat => n.testBit i) eq
    simp [hi,hb] at e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    cases hs : s.testBit i with
    | false => simp [hs]
    | true => simp [hs, Bool.eq_false_iff.mpr (h i hs)]

private theorem hole_iff (B s q : Nat) :
    (∀ i, (stones s i ∧ ¬stones B i) ↔ i = q) ↔ s ^^^ (B &&& s) = bit q := by
  have e : s ^^^ (B &&& s) = without s B := by rw [Nat.and_comm B s]; rfl
  rw [e,Nat.eq_iff_testBit_eq]
  refine forall_congr' fun i => ?_
  rw [without_test,bit_test, Bool.eq_iff_iff]
  simp [stones,eq_comm (a := q)]

private theorem inter_cells (B s : Nat) :
    (fun i => stones s i ∧ stones B i) = stones (B &&& s) := by
  funext i; simp [stones,and_comm]

private theorem fits_iff (B W q : Nat) (S : Cells) (a : Band) :
    Fits B W (pattern a) q S ↔
      a.core ^^^ (B &&& a.core) = bit q ∧ B &&& a.noBlack = 0 ∧
      W &&& a.noWhite = 0 ∧ S = stones (B &&& a.core) := by
  simp only [Fits,pattern,hole_iff,erase_iff,inter_cells]

private theorem membership {B : Nat} {ls : List Band} {c : Candidate} :
    c ∈ candidates B ls ↔
    ∃ a ∈ ls, (∃ q, a.core ^^^ (B &&& a.core) = bit q) ∧ B &&& a.noBlack = 0 ∧
      c = ⟨B &&& a.core,a.core ^^^ (B &&& a.core),a.noWhite⟩ := by
  simp only [candidates,List.mem_filterMap]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  rw [← oneBit]
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  split
  case isTrue h => simp [h,eq_comm]
  case isFalse h => simp [h,← and_assoc]

private theorem stones_inj {n m : Nat} (h : stones n = stones m) : n = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  exact iff_of_eq (congrFun h i)

private theorem formation_iff {B W : Nat} {ls : List Band} {family : Pattern → Prop}
    (repr : ∀ t, family t ↔ ∃ a ∈ ls, t = pattern a)
    (test : Nat → Bool) (S : Cells) :
    Formation B W family (fun q => test (bit q) = true) S ↔
      ∃ c ∈ candidates B ls, W &&& c.noWhite = 0 ∧ S = stones c.stones ∧ test c.gap = true := by
  constructor
  · rintro ⟨t,q,f,hit,yes⟩
    obtain ⟨a,ha,rfl⟩ := (repr t).mp f
    obtain ⟨gap,bk,wh,s⟩ := (fits_iff ..).mp hit
    exact ⟨_,membership.mpr ⟨a,ha,⟨q,gap⟩,bk,rfl⟩,wh,s,by dsimp; rwa [gap]⟩
  · rintro ⟨c,hc,wh,s,yes⟩
    obtain ⟨a,ha,⟨q,gap⟩,bk,rfl⟩ := membership.mp hc
    exact ⟨_,q,(repr _).mpr ⟨a,ha,rfl⟩,(fits_iff ..).mpr ⟨gap,bk,wh,s⟩,by dsimp; rwa [← gap]⟩

private theorem pair_iff {B W : Nat} {ls : List Band} {family : Pattern → Prop}
    (repr : ∀ t, family t ↔ ∃ a ∈ ls, t = pattern a) (test : Nat → Bool)
    (legal : Nat → Prop)
    (test_eq : ∀ t q S, family t → Fits B W t q S → (test (bit q) = true ↔ legal q)) :
    pair W (candidates B ls) test = true ↔ Double (Formation B W family legal) := by
  have occ (S : Cells) : Formation B W family legal S ↔
      ∃ c ∈ candidates B ls, W &&& c.noWhite = 0 ∧ S = stones c.stones ∧ test c.gap = true := by
    rw [← formation_iff repr]
    refine exists_congr fun t => exists_congr fun q =>
      and_congr_right fun ht => and_congr_right fun h => ?_
    exact (test_eq t q S ht h).symm
  simp only [Double,occ,pair,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  constructor
  · rintro ⟨r,hr,cr,s,hs,⟨⟨ne,cs⟩,vr⟩,vs⟩
    exact ⟨_,_,fun e => ne (stones_inj e),⟨r,hr,cr,rfl,vr⟩,⟨s,hs,cs,rfl,vs⟩⟩
  · rintro ⟨_,_,ne,⟨r,hr,cr,rfl,vr⟩,⟨s,hs,cs,rfl,vs⟩⟩
    exact ⟨r,hr,cr,s,hs,⟨⟨fun eq => ne (congrArg stones eq),cs⟩,vr⟩,vs⟩

/-! ### Correctness of the recursive test -/
private theorem inside_lt {a : Direction} {b j q : Nat} {k : Int} (h : point b a j k q) :
    q < 225 := by
  obtain ⟨ok,rfl⟩ := h
  unfold Inside at ok
  unfold index
  omega

private theorem fresh_gap {b B W q : Nat} {t : Pattern} {S : Cells}
    (f : StraightTarget b t) (h : Fits B W t q S) : Fresh B q := by
  obtain ⟨a,j,_,_,_,_,rfl⟩ := f
  obtain ⟨hq,free⟩ := (h.1 q).mpr rfl
  refine ⟨?_,free⟩
  rcases hq with (e|e|e|e) <;> exact inside_lt e

private theorem add_increases {B q : Nat} (h : Fresh B q) : B < B ||| bit q := by
  apply Nat.lt_of_le_of_ne Nat.left_le_or
  intro e
  have u := congrArg (fun s : Nat => s.testBit q) e
  apply h.2
  simpa [stones] using u

private theorem add_bounded {B q : Nat} (hB : B < 2^225) (h : Fresh B q) :
    B ||| bit q < 2^225 := by
  apply Nat.or_lt_two_pow hB
  simp only [bit,Nat.shiftLeft_eq,Nat.one_mul]
  exact Nat.pow_lt_pow_right (by decide) h.1

/-- The executable classifier is equivalent to the occurrence-based
coordinate rule. The Black board has no out-of-range bits. -/
theorem foul_iff (B W b : Nat) (hB : B < 2^225) (hb : b < 225) :
    Renju.foul B W b = true ↔ Foul B W b := by
  rw [Renju.foul, Foul]
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,
    local_exact_iff _ _ hb,long_iff B b hb,Win,or_assoc]
  refine and_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ ?_))
  · apply pair_iff (five_repr hb)
    intros
    simp [anyGap]
  · apply pair_iff (three_repr hb)
    intro t q S f fits
    have hq := fresh_gap f fits
    have ih := foul_iff (B ||| bit q) W q (add_bounded hB hq) hq.1
    have log : (bit q).log2 = q := by simp [bit,Nat.shiftLeft_eq,Nat.log2_two_pow]
    simp only [add_increases hq,hB,and_self,dite_true,log,Bool.and_eq_true,
      Bool.not_eq_true',Bool.eq_false_iff,Ne,ih,local_exact_iff _ _ hq.1]
    exact ⟨fun h => ⟨hq,h⟩,fun ⟨_,h⟩ => h⟩
termination_by (unfilled B).length
decreasing_by exact fewer hq

theorem legal_iff (B W b : Nat) (hB : B < 2^225) (hb : b < 225) :
    Renju.foul B W b = false ↔ ¬Foul B W b := by
  rw [Bool.eq_false_iff,Ne,foul_iff B W b hB hb]


end Renju.FoulSpec
