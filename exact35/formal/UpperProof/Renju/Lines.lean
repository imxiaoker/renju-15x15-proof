import Renju.Bits

/-!
Bit-parallel line predicates on the unpadded 15 × 15 board. Intermediate
line masks are indexed by the first cell of a segment. A shift by k·d aligns
cell k of every segment with its first cell. Start masks exclude wraparound.
-/
namespace Renju

private structure Axis where
  d : Nat
  starts : Nat
  hasPrev : Nat
  hasNext : Nat

/-- All steps point right or down. The neighbouring cells at offsets -1 and 5
    matter only for Black, whose completed run must have length exactly five. -/
private def mkAxis (dx dy : Int) : Axis :=
  let valid := fun (p : Nat) (k : Int) =>
    let x := Int.ofNat (p % 15) + k * dx
    let y := Int.ofNat (p / 15) + k * dy
    decide (0 ≤ x ∧ x < 15 ∧ 0 ≤ y ∧ y < 15)
  let mask := fun k => (List.range 225).foldl (fun m p =>
    if valid p k then m ||| bit p else m) 0
  ⟨(15 * dy + dx).toNat, mask 4, mask (-1), mask 5⟩

private def east : Axis := mkAxis 1 0
private def south : Axis := mkAxis 0 1
private def sw : Axis := mkAxis (-1) 1
private def se : Axis := mkAxis 1 1

@[inline] private def oneOf (d S : Nat) : Nat :=
  S ||| (S >>> d) ||| (S >>> (2*d)) ||| (S >>> (3*d)) ||| (S >>> (4*d))

@[inline] private def allOf (d S : Nat) : Nat :=
  S &&& (S >>> d) &&& (S >>> (2*d)) &&& (S >>> (3*d)) &&& (S >>> (4*d))

/-- At least four occupied. Either both outer pairs are full or the middle
    cell is occupied and three of the four outside cells are occupied. -/
@[inline] private def fourOf (d S : Nat) : Nat :=
  let b := S >>> d
  let c := S >>> (2*d)
  let e := S >>> (3*d)
  let f := S >>> (4*d)
  let left := S &&& b
  let right := e &&& f
  (left &&& right) ||| (c &&& ((left &&& (e ||| f)) ||| ((S ||| b) &&& right)))

@[inline] private def threeOf (d S : Nat) : Nat :=
  let b := S >>> d
  let c := S >>> (2*d)
  let e := S >>> (3*d)
  let f := S >>> (4*d)
  let left := S &&& b
  let right := e &&& f
  (left &&& (e ||| f)) ||| ((S ||| b) &&& right) |||
    (c &&& (left ||| right ||| ((S ||| b) &&& (e ||| f))))

/-- For each legal start with four Black stones, exclude any Black stone
    immediately before or after the five-cell segment. Project each hole
    back to the corresponding board coordinate. -/
private def finishLine (axis : Axis) (B : Nat) : Nat :=
  let d := axis.d
  let positions := axis.starts &&& fourOf d B
  if positions == 0 then 0 else
    let before := axis.hasPrev &&& (B <<< d)
    let after := axis.hasNext &&& (B >>> (5*d))
    let s := without positions (before ||| after)
    without s B ||| (without s (B >>> d) <<< d) |||
      (without s (B >>> (2*d)) <<< (2*d)) ||| (without s (B >>> (3*d)) <<< (3*d)) |||
      (without s (B >>> (4*d)) <<< (4*d))

/-- Points that would give Black an exact five. White occupancy is checked
    separately by the caller. This predicate takes priority over fouls. -/
def wins (B : Nat) : Nat :=
  finishLine east B ||| finishLine south B ||| finishLine sw B ||| finishLine se B

private def whiteLine (a : Axis) (W w : Nat) : Bool :=
  (a.starts &&& allOf a.d (W ||| bit w) &&& oneOf a.d (bit w)) != 0

/-- A contiguous five containing the new White stone. Longer runs also win. -/
def whiteWin (W w : Nat) : Bool :=
  whiteLine east W w || whiteLine south W w || whiteLine sw W w || whiteLine se W w

/-- An immediate White win requires four fixed White stones, or three
    fixed White stones and a possible location for the single further stone. -/
@[inline] private def danger (d W X : Nat) : Nat :=
  let f := fourOf d W
  if X == 0 then f else
    let t := threeOf d W
    if t == 0 then f else f ||| (t &&& oneOf d X)

private def quietLine (a : Axis) (B W X : Nat) : Bool :=
  let s := a.starts &&& danger a.d W X
  s == 0 || s &&& oneOf a.d B == s

/-- Sufficient condition excluding an immediate White win on every
    represented board. The soundness theorem below justifies this shortcut. -/
def quiet (B W X : Nat) : Bool :=
  quietLine east B W X && quietLine south B W X && quietLine sw B W X &&
  quietLine se B W X

private theorem loseOne {W w d i : Nat} (hd : d > 0)
    (h : (allOf d (W ||| bit w)).testBit i = true) :
    (fourOf d W).testBit i = true := by
  simp only [fourOf, allOf, Nat.testBit_and, Nat.testBit_or,
    Nat.testBit_shiftRight, bit_test, decide_eq_true_eq,
    Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  grind

private theorem loseAnother {W x d i : Nat} (hd : d > 0)
    (h : (fourOf d (W ||| bit x)).testBit i = true) :
    (threeOf d W).testBit i = true := by
  simp only [threeOf, fourOf, Nat.testBit_and, Nat.testBit_or,
    Nat.testBit_shiftRight, bit_test, decide_eq_true_eq,
    Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  grind

private theorem fourOrHit {W X x d i : Nat} (hx : X.testBit x = true)
    (h : (fourOf d (W ||| bit x)).testBit i = true) :
    (fourOf d W).testBit i = true ∨ (oneOf d X).testBit i = true := by
  simp only [oneOf, fourOf, Nat.testBit_and, Nat.testBit_or,
    Nat.testBit_shiftRight, bit_test, decide_eq_true_eq,
    Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  grind

private theorem dangerOfFour {d W X i : Nat} (h : (fourOf d W).testBit i = true) :
    (danger d W X).testBit i = true := by
  unfold danger
  split <;> simp [h]
  split <;> simp [h]

private theorem dangerOfFive {d W X V w i : Nat} (hd : d > 0)
    (hx : V = W ∨ ∃ x, X.testBit x = true ∧ V = W ||| bit x)
    (h : (allOf d (V ||| bit w)).testBit i = true) :
    (danger d W X).testBit i = true := by
  have f := loseOne hd h
  rcases hx with rfl | ⟨x, atX, rfl⟩
  · exact dangerOfFour f
  rcases fourOrHit atX f with g | b
  · exact dangerOfFour g
  have t := loseAnother hd f
  have hX : X ≠ 0 := by intro e; simp [e] at atX
  have ht : threeOf d W ≠ 0 := by intro e; simp [e] at t
  simp [danger, hX, ht, t, b]

private theorem noBlock {B V w d i : Nat} (hb : B.testBit w = false)
    (disj : B &&& V = 0)
    (h : (allOf d (V ||| bit w)).testBit i = true) :
    (oneOf d B).testBit i = false := by
  have empty : ∀ k, (V ||| bit w).testBit k = true → B.testBit k = false := by
    intro k hit
    simp only [Nat.testBit_or, Bool.or_eq_true, bit_test, decide_eq_true_eq] at hit
    rcases hit with v | rfl
    · have t := congrArg (fun s : Nat => s.testBit k) disj
      simpa [v] using t
    · exact hb
  simp only [allOf, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩
  simp [oneOf, Nat.testBit_shiftRight, empty _ a, empty _ b, empty _ c, empty _ e, empty _ f]

private theorem quietLine_sound {a : Axis} {B W X V w : Nat}
    (hd : a.d > 0) (h : quietLine a B W X = true)
    (hx : V = W ∨ ∃ x, X.testBit x = true ∧ V = W ||| bit x)
    (hb : B.testBit w = false) (disj : B &&& V = 0) :
    whiteLine a V w = false := by
  apply Bool.eq_false_iff.mpr
  intro win
  simp only [whiteLine, bne_iff_ne] at win
  have z := Nat.testBit_log2 win
  simp only [Nat.testBit_and, Bool.and_eq_true] at z
  obtain ⟨⟨start, five⟩, _⟩ := z
  have target := dangerOfFive hd hx five
  have clear := noBlock hb disj five
  let s := a.starts &&& danger a.d W X
  let i := (a.starts &&& allOf a.d (V ||| bit w) &&& oneOf a.d (bit w)).log2
  have hit : s.testBit i = true := by
    simp only [s, Nat.testBit_and, Bool.and_eq_true]
    exact ⟨start, target⟩
  change (oneOf a.d B).testBit i = false at clear
  have covered : s = 0 ∨ s &&& oneOf a.d B = s := by
    simpa only [quietLine, Bool.or_eq_true, beq_iff_eq] using h
  rcases covered with z | c
  · simp [z] at hit
  have b := congrArg (fun t : Nat => t.testBit i) c
  simp [hit, clear] at b

theorem quiet_sound {B W X V w : Nat}
    (h : quiet B W X = true)
    (hx : V = W ∨ ∃ x, X.testBit x = true ∧ V = W ||| bit x)
    (hb : B.testBit w = false) (disj : B &&& V = 0) :
    whiteWin V w = false := by
  simp only [quiet, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨p,q⟩,r⟩,s⟩
  have a := quietLine_sound (by decide : east.d > 0) p hx hb disj
  have b := quietLine_sound (by decide : south.d > 0) q hx hb disj
  have c := quietLine_sound (by decide : sw.d > 0) r hx hb disj
  have e := quietLine_sound (by decide : se.d > 0) s hx hb disj
  simp [whiteWin, a, b, c, e]

end Renju
