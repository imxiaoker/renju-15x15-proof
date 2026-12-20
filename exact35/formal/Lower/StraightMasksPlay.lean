import Lower.BundleWordsDirectState

/-! Pointwise operations for the ordinary transitions. Writing each lane
directly gives the native compiler a fixed offset for every word.
The equalities below compare the entire output states. -/
namespace Renju.Lower.WordsDirect.Position

open Words (Mask)

namespace Lanes

@[noinline] def stone (x : Nat) : Nat :=
  if x < 225 then Seg.grid bit x else bit x

theorem stone_eq (x : Nat) : stone x = bit x := by
  unfold stone
  split
  · exact Seg.grid_get _ ‹_›
  rfl

@[inline] def combine (x y : Mask) : Mask :=
  ⟨x.w0 ||| y.w0, x.w1 ||| y.w1,
    x.w2 ||| y.w2, x.w3 ||| y.w3,
    x.w4 ||| y.w4, x.w5 ||| y.w5,
    x.w6 ||| y.w6, x.w7 ||| y.w7,
    x.w8 ||| y.w8, x.w9 ||| y.w9,
    x.w10 ||| y.w10, x.w11 ||| y.w11,
    x.w12 ||| y.w12, x.w13 ||| y.w13,
    x.w14 ||| y.w14⟩

@[inline] def delta (x y : Mask) : Mask :=
  ⟨x.w0 ^^^ y.w0, x.w1 ^^^ y.w1,
    x.w2 ^^^ y.w2, x.w3 ^^^ y.w3,
    x.w4 ^^^ y.w4, x.w5 ^^^ y.w5,
    x.w6 ^^^ y.w6, x.w7 ^^^ y.w7,
    x.w8 ^^^ y.w8, x.w9 ^^^ y.w9,
    x.w10 ^^^ y.w10, x.w11 ^^^ y.w11,
    x.w12 ^^^ y.w12, x.w13 ^^^ y.w13,
    x.w14 ^^^ y.w14⟩

@[inline] def flip (x : Mask) : Mask :=
  ⟨x.w0 ^^^ 0xffffffffffffffff, x.w1 ^^^ 0xffffffffffffffff,
    x.w2 ^^^ 0xffffffffffffffff, x.w3 ^^^ 0xffffffffffffffff,
    x.w4 ^^^ 0xffffffffffffffff, x.w5 ^^^ 0xffffffffffffffff,
    x.w6 ^^^ 0xffffffffffffffff, x.w7 ^^^ 0xffffffffffffffff,
    x.w8 ^^^ 0xffffffffffffffff, x.w9 ^^^ 0xffffffffffffffff,
    x.w10 ^^^ 0xffffffffffffffff, x.w11 ^^^ 0xffffffffffffffff,
    x.w12 ^^^ 0xffffffffffffffff, x.w13 ^^^ 0xffffffffffffffff,
    x.w14 ^^^ 0xffffffffffffffff⟩

@[inline] def cut (x y : Mask) : Mask :=
  ⟨x.w0 &&& y.w0, x.w1 &&& y.w1,
    x.w2 &&& y.w2, x.w3 &&& y.w3,
    x.w4 &&& y.w4, x.w5 &&& y.w5,
    x.w6 &&& y.w6, x.w7 &&& y.w7,
    x.w8 &&& y.w8, x.w9 &&& y.w9,
    x.w10 &&& y.w10, x.w11 &&& y.w11,
    x.w12 &&& y.w12, x.w13 &&& y.w13,
    x.w14 &&& y.w14⟩

@[inline] def grow (x y k t : Mask) : Mask :=
  ⟨(y.w0 &&& k.w0) ||| (x.w0 &&& t.w0), (y.w1 &&& k.w1) ||| (x.w1 &&& t.w1),
    (y.w2 &&& k.w2) ||| (x.w2 &&& t.w2), (y.w3 &&& k.w3) ||| (x.w3 &&& t.w3),
    (y.w4 &&& k.w4) ||| (x.w4 &&& t.w4), (y.w5 &&& k.w5) ||| (x.w5 &&& t.w5),
    (y.w6 &&& k.w6) ||| (x.w6 &&& t.w6), (y.w7 &&& k.w7) ||| (x.w7 &&& t.w7),
    (y.w8 &&& k.w8) ||| (x.w8 &&& t.w8), (y.w9 &&& k.w9) ||| (x.w9 &&& t.w9),
    (y.w10 &&& k.w10) ||| (x.w10 &&& t.w10), (y.w11 &&& k.w11) ||| (x.w11 &&& t.w11),
    (y.w12 &&& k.w12) ||| (x.w12 &&& t.w12), (y.w13 &&& k.w13) ||| (x.w13 &&& t.w13),
    (y.w14 &&& k.w14) ||| (x.w14 &&& t.w14)⟩

@[inline] def update (s : Words.Hist) (k t : Mask) : Words.Hist :=
  ⟨cut s.rawZ k,grow s.rawZ s.rawO k t,grow s.rawO s.rawT k t,
    grow s.rawT s.rawH k t,grow s.rawH s.rawF k t⟩

@[inline] def close (s : Words.Hist) (k : Mask) : Words.Hist :=
  ⟨cut s.rawZ k,cut s.rawO k,cut s.rawT k,cut s.rawH k,cut s.rawF k⟩

open Boundaries

@[inline] def play (a : Boundaries) (b w : Nat) : Boundaries :=
  ⟨cut (cut a.straight (row acceptBlack b)) (row acceptWhite w),
    cut a.unopposed (row ends b)⟩

@[inline] def hide (a : Boundaries) (w : Nat) : Boundaries :=
  ⟨cut a.straight (row acceptWhite w),a.unopposed⟩

theorem combine_eq (x y : Mask) : combine x y = x.merge y := rfl
theorem delta_eq (x y : Mask) : delta x y = x.delta y := rfl
theorem flip_eq (x : Mask) : flip x = x.invert := rfl
theorem cut_eq (x y : Mask) : cut x y = x.block y := rfl
theorem grow_eq (x y k t : Mask) : grow x y k t = Mask.promote x y k t := rfl
theorem update_eq (s : Words.Hist) (k t : Mask) : update s k t = s.update k t := by
  simp only [update,grow_eq,cut_eq,Words.Hist.update]
theorem close_eq (s : Words.Hist) (k : Mask) : close s k = s.block k := by
  simp only [close,cut_eq,Words.Hist.block]
private theorem moveParts (a : Boundaries) (x y t : Mask) :
    Boundaries.mk (cut (cut a.straight x) y) (cut a.unopposed t) =
      Boundaries.mk ((a.straight.block x).block y) (a.unopposed.block t) := by
  simp only [cut_eq]
private theorem hideParts (a : Boundaries) (x : Mask) :
    Boundaries.mk (cut a.straight x) a.unopposed =
      Boundaries.mk (a.straight.block x) a.unopposed := by
  simp only [cut_eq]
theorem play_eq (a : Boundaries) (b w : Nat) : play a b w = a.play b w := by
  exact moveParts a (row acceptBlack b) (row acceptWhite w) (row ends b)
theorem hide_eq (a : Boundaries) (w : Nat) : hide a w = a.hide w := by
  exact hideParts a (row acceptWhite w)

end Lanes

def nextMove (a : Position) (b w : Nat) : Position :=
  let x := Words.hits b
  let y := Words.hits w
  let drop := Lanes.combine x y
  let keep := Lanes.flip drop
  ⟨a.B ||| Lanes.stone b,a.W ||| Lanes.stone w,
    Lanes.update a.p keep (Lanes.delta drop y),
    Lanes.update a.q keep (Lanes.delta drop x),Lanes.play a.m b w⟩

def nextHide (a : Position) (w : Nat) : Position :=
  let y := Words.hits w
  let keep := Lanes.flip y
  ⟨a.B,a.W ||| Lanes.stone w,Lanes.close a.p keep,Lanes.update a.q keep y,
    Lanes.hide a.m w⟩

private theorem move_eq (a : Position) (b w : Nat) (x y : Mask) :
    Position.mk (a.B ||| Lanes.stone b) (a.W ||| Lanes.stone w)
      (Lanes.update a.p (Lanes.flip (Lanes.combine x y)) (Lanes.delta (Lanes.combine x y) y))
      (Lanes.update a.q (Lanes.flip (Lanes.combine x y)) (Lanes.delta (Lanes.combine x y) x))
      (Lanes.play a.m b w) =
    Position.mk (a.B ||| bit b) (a.W ||| bit w)
      (a.p.update (x.merge y).invert ((x.merge y).delta y))
      (a.q.update (x.merge y).invert ((x.merge y).delta x)) (a.m.play b w) := by
  simp only [Lanes.stone_eq,Lanes.update_eq,Lanes.combine_eq,Lanes.delta_eq,
    Lanes.flip_eq,Lanes.play_eq]

private theorem hide_eq (a : Position) (w : Nat) (y : Mask) :
    Position.mk a.B (a.W ||| Lanes.stone w) (Lanes.close a.p (Lanes.flip y))
      (Lanes.update a.q (Lanes.flip y) y) (Lanes.hide a.m w) =
    Position.mk a.B (a.W ||| bit w) (a.p.block y.invert)
      (a.q.update y.invert y) (a.m.hide w) := by
  simp only [Lanes.stone_eq,Lanes.update_eq,Lanes.close_eq,Lanes.flip_eq,Lanes.hide_eq]

theorem nextMove_eq (a : Position) (b w : Nat) :
    a.nextMove b w = a.quickPlay b w := by
  exact move_eq a b w (Words.hits b) (Words.hits w)

theorem nextHide_eq (a : Position) (w : Nat) :
    a.nextHide w = a.quickHide w := by
  exact hide_eq a w (Words.hits w)

theorem Good.nextStep {a : Position} {k r b w : Nat} (g : a.Good (k+1) r)
    (v : Vacant a.B a.W b) (t : Vacant (a.B ||| bit b) a.W w) :
    (a.nextMove b w).Good k r := by
  rw [nextMove_eq]
  exact g.quickStep v t

theorem Good.nextShift {a : Position} {k r w : Nat} (g : a.Good (k+1) r)
    (v : Vacant a.B a.W w) : (a.nextHide w).Good k (r+1) := by
  rw [nextHide_eq]
  exact g.quickShift v

end Renju.Lower.WordsDirect.Position
