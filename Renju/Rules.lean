import Renju.Bits

/-!
# Black's forbidden moves

The position already includes the newly played Black stone `b`.
Rows are indexed A15 = 0 through O1 = 224. Only formations through b
count. The rule is defined on actual stones, independently of the strategy.
-/
namespace Renju
namespace Forbidden

/-- A five-cell interval (testing fours) or the four internal cells of
a six-cell interval (testing threes). A candidate must be missing just
one Black stone in `core`. The remaining two masks say which cells must
be free of Black or White respectively. -/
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

/-- The bit of the point displaced from b along direction (dx,dy), or
zero for points off the board. -/
private def atOffset (b : Nat) (dx dy k : Int) : Nat :=
  let x := (b % 15 : Nat) + k * dx
  let y := (b / 15 : Nat) + k * dy
  if 0 ≤ x ∧ x < 15 ∧ 0 ≤ y ∧ y < 15 then bit (15 * y.toNat + x.toNat) else 0

/-- Enumerate exactly the length 5 and 6 intervals through b on four
axes. For a straight four both end moves must form exact fives, so
neither of the cells beyond the two open ends may be Black. -/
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

/-- Every candidate consists of all but one of its required core cells.
The one-bit test recognizes positive powers of two. -/
@[inline] def candidates (B : Nat) (lines : List Band) : List Candidate :=
  lines.filterMap fun a =>
    let occupied := B &&& a.core
    let missing := a.core ^^^ occupied
    if missing != 0 && missing &&& (missing-1) == 0 && B &&& a.noBlack == 0 then
      some ⟨occupied, missing, a.noWhite⟩
    else none

/-- Two distinct *sets of stones*, even if collinear. An open four
with two ends contributes one four. A three can have multiple extensions. -/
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

/-- Removing White stones can never eliminate a *geometric* candidate.
This lemma makes no monotonicity assumption on recursively legal threes. -/
theorem pair_sub {W V : Nat} {ls : List Candidate} {valid : Nat → Bool}
    (hw : sub W V) (h : pair V ls valid = true) : pair W ls anyGap = true := by
  simp only [pair, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨r, hr, cr, s, hs, ⟨⟨ne, cs⟩, _⟩, _⟩ := h
  exact ⟨r, hr, clear_of_sub hw cr, s, hs, ⟨⟨ne, clear_of_sub hw cs⟩, rfl⟩, rfl⟩

end Forbidden
open Forbidden

/-- Black's foul verdict after playing b. An exact five takes precedence.
An extension of a three must produce a straight four without winning, and
must itself pass the entire forbidden-move test. Each recursive call adds
a missing Black stone. The bounded numeric measure eliminates depth cutoffs. -/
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

/-- A sufficient condition for absence of a foul, without evaluating
any recursive extensions. -/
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

/-- A single check covers all possible locations of the unspecified
White stone. If either double formation is geometrically possible we
re-evaluate every individual placement, including the full recursion. -/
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
