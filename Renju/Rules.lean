import Renju.Bits

/-!
Black's new stone at `b` is already in `B`. Only formations through that stone count
towards a foul.
-/
namespace Renju
namespace Forbidden

/-- For a four, `core` spans five cells. For a three, it spans the middle four cells of a
six. In either case Black is one stone short. The other two masks specify where Black and
White stones would block the formation. -/
structure Band where
  core : Nat
  noBlack : Nat
  noWhite : Nat
  deriving Inhabited

structure Local where
  fives : List Band
  sixes : List Nat
  straights : List Band
  deriving Inhabited

/-- The bit for the point `k` steps from `b` in the given direction, or zero off the board. -/
private def atOffset (b : Nat) (dx dy k : Int) : Nat :=
  let x := (b % 15 : Nat) + k * dx
  let y := (b / 15 : Nat) + k * dy
  if 0 ≤ x ∧ x < 15 ∧ 0 ≤ y ∧ y < 15 then bit (15 * y.toNat + x.toNat) else 0

/-- Enumerate fives and sixes through `b` along all four axes. Both ends of a straight four
must yield exact fives, so neither open end can have a Black stone just beyond it. -/
def localGeometry (b : Nat) : Local := Id.run do
  let mut fives := []
  let mut sixes := []
  let mut straights := []
  for (dx,dy) in [(1,0),(0,1),(1,1),(-1,1)] do
    for j in [:6] do
      let p := fun k : Int => atOffset b dx dy (k - j)
      if p 0 != 0 && p 4 != 0 then
        let w := p 0 ||| p 1 ||| p 2 ||| p 3 ||| p 4
        if j < 5 then
          fives := (⟨w, p (-1) ||| p 5, w⟩ : Band) :: fives
        if p 5 != 0 then
          let s := w ||| p 5
          sixes := s :: sixes
          if 0 < j && j < 5 then
            let core := p 1 ||| p 2 ||| p 3 ||| p 4
            straights := (⟨core, p (-1) ||| p 0 ||| p 5 ||| p 6, s⟩ : Band) :: straights
  return ⟨fives, sixes, straights⟩

private def table : Array Local := (Array.range 225).map localGeometry
@[inline] def geometry (b : Nat) : Local := table[b]?.getD default

def exact (B b : Nat) : Bool :=
  (geometry b).fives.any fun a => B &&& a.core == a.core && B &&& a.noBlack == 0

def long (B b : Nat) : Bool :=
  (geometry b).sixes.any fun s => B &&& s == s

structure Candidate where
  stones : Nat
  gap : Nat
  noWhite : Nat

/-- A core is one Black stone short exactly when `missing` has a single set bit. -/
@[inline] def candidates (B : Nat) (lines : List Band) : List Candidate :=
  lines.filterMap fun a =>
    let occupied := B &&& a.core
    let missing := a.core ^^^ occupied
    if missing != 0 && missing &&& (missing-1) == 0 && B &&& a.noBlack == 0 then
      some ⟨occupied, missing, a.noWhite⟩
    else none

/-- Count formations by their Black stones. A straight four has two winning points but counts
once. A three may likewise have several extensions. -/
@[inline] def pair (W : Nat) (ls : List Candidate) (valid : Nat → Bool) : Bool :=
  ls.any fun r => (W &&& r.noWhite == 0) &&
    ls.any fun s => (r.stones != s.stones) && (W &&& s.noWhite == 0) &&
      valid r.gap && valid s.gap

@[inline] def anyGap (_ : Nat) : Bool := true

theorem clear_of_sub {W V m : Nat} (hw : sub W V) (h : V &&& m = 0) : W &&& m = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hj := congrArg (fun n : Nat => n.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at hj ⊢
  cases hs : W.testBit i with
  | false => rfl
  | true => rwa [hw i hs] at hj

/-- Removing White stones preserves the two geometric candidates. Their extensions may change
legality, so the conclusion uses `anyGap`. -/
theorem pair_sub {W V : Nat} {ls : List Candidate} {valid : Nat → Bool}
    (hw : sub W V) (h : pair V ls valid = true) : pair W ls anyGap = true := by
  simp only [pair, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨r, hr, cr, s, hs, ⟨⟨ne, cs⟩, _⟩, _⟩ := h
  exact ⟨r, hr, clear_of_sub hw cr, s, hs, ⟨⟨ne, clear_of_sub hw cs⟩, rfl⟩, rfl⟩

end Forbidden
open Forbidden

/-- An exact five wins first. A three counts only if the same extension makes a straight four
without winning or committing a foul. Each recursive call adds a Black stone, decreasing
`2^225 - B`. -/
def foul (B W b : Nat) : Bool :=
  !exact B b && (
    long B b ||
    pair W (candidates B (geometry b).fives) anyGap ||
    pair W (candidates B (geometry b).straights) (fun gap =>
      let T := B ||| gap
      if _hm : B < T ∧ B < 2^225 then
        !exact T gap.log2 && !foul T W gap.log2
      else false))
termination_by 2^225 - B
decreasing_by omega

/-- With no overline and no geometric pair of fours or threes, the move needs no recursive
test. -/
def clearGeometry (B W b : Nat) : Bool :=
  !long B b &&
  !pair W (candidates B (geometry b).fives) anyGap &&
  !pair W (candidates B (geometry b).straights) anyGap

theorem clearGeometry_sound {B W b V : Nat} (h : clearGeometry B W b = true) (hw : sub W V) :
    foul B V b = false := by
  simp [clearGeometry] at h
  apply Bool.eq_false_iff.mpr
  intro bad
  rw [foul] at bad
  simp only [Bool.and_eq_true, Bool.or_eq_true] at bad
  rcases bad.2 with ((z|z)|z)
  · exact Bool.false_ne_true (h.1.1.symm.trans z)
  · exact Bool.false_ne_true (h.1.2.symm.trans (pair_sub hw z))
  · exact Bool.false_ne_true (h.2.symm.trans (pair_sub hw z))

/-- Try the fixed White stones first. If they leave a possible foul, run the recursive test
for each possible placement of the remaining stone. -/
def safe (B W X b : Nat) : Bool :=
  clearGeometry B W b ||
    if X == 0 then !foul B W b else every X fun x => !foul B (W ||| bit x) b

theorem safe_sound {B W X b V : Nat} (h : safe B W X b = true)
    (hv : Realizes W X V) : foul B V b = false := by
  rcases Bool.or_eq_true_iff.mp h with g|r
  · apply clearGeometry_sound g
    rcases hv with ⟨_,rfl⟩ | ⟨x,_,rfl⟩
    · exact fun _ hx => hx
    · intro i hi; simp [hi]
  · rcases hv with ⟨rfl,rfl⟩ | ⟨x,hx,rfl⟩
    · simpa using r
    · have nz : X ≠ 0 := by intro e; simp [e] at hx
      simp only [beq_iff_eq, nz, ite_false] at r
      simpa using every_sound r hx

end Renju
