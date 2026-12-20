import Lower.BundleWordsScan
import Lower.StraightMasksSeed

/-! Each ordinary reply updates the two boundary masks and both occupancy
histograms by native word operations. Their Nat views are proof interfaces. -/
namespace Renju.Lower.WordsDirect
open Words (Mask)

structure Boundaries where
  straight : Mask
  unopposed : Mask
  deriving Inhabited

namespace Boundaries

def view (v : Boundaries) : Seg.Filters.Active := ⟨v.straight.view,v.unopposed.view⟩

def pack (m : Seg.Filters.Active) : Boundaries := ⟨Mask.pack m.straight,Mask.pack m.unopposed⟩

def tabulate (f : Nat → Nat) : Array Mask := (Array.range 225).map fun i => Mask.pack (f i)
@[inline] def row (table : Array Mask) (i : Nat) : Mask := table[i]?.getD default

theorem row_ok (f : Nat → Nat) {i : Nat} (hi : i < 225) :
    row (tabulate f) i = Mask.pack (f i) := by
  simp [row,tabulate,hi]

def acceptBlack := tabulate Seg.Filters.bOkay
def acceptWhite := tabulate Seg.Filters.wOkay
def ends := tabulate Seg.Filters.eOkay

def play (a : Boundaries) (b w : Nat) : Boundaries :=
  ⟨(a.straight.block (row acceptBlack b)).block (row acceptWhite w),
    a.unopposed.block (row ends b)⟩

def hide (a : Boundaries) (w : Nat) : Boundaries :=
  ⟨a.straight.block (row acceptWhite w),a.unopposed⟩

theorem play_eq (a : Boundaries) {b w : Nat} (hb : b < 225) (hw : w < 225) :
    (a.play b w).view = Seg.Filters.advance a.view b w := by
  simp only [view,play,ends,acceptBlack,acceptWhite,row_ok _ hb,row_ok _ hw,
    Mask.block_pack,Seg.Filters.advance]

theorem hide_eq (a : Boundaries) {w : Nat} (hw : w < 225) :
    (a.hide w).view = Seg.Filters.hide a.view w := by
  simp only [view,hide,acceptWhite,row_ok _ hw,Mask.block_pack,Seg.Filters.hide]

theorem pack_ok {m : Seg.Filters.Active} {B W : Nat} (h : Seg.Filters.Good m B W) :
    Seg.Filters.Good (pack m).view B W := by
  constructor
  · intro i hi
    exact (Mask.pack_bit hi _).trans (h.straight_bit i hi)
  · intro i hi
    exact (Mask.pack_bit hi _).trans (h.ends_bit i hi)

end Boundaries

structure Position where
  B : Nat
  W : Nat
  p : Words.Hist
  q : Words.Hist
  m : Boundaries
  deriving Inhabited

namespace Position

@[inline] def base (a : Position) : Words.Position := ⟨a.B,a.W,a.p,a.q⟩

structure Good (a : Position) (k r : Nat) : Prop where
  core : a.base.Good k r
  masks : Seg.Filters.Good a.m.view a.B a.W

theorem Good.width {a : Position} {k r : Nat} (g : a.Good k r) :
    Seg.Width a.B a.W k r := g.core.width

theorem Good.black {a : Position} {k r : Nat} (g : a.Good k r) :
    a.p.view.Good a.B a.W := g.core.black

theorem Good.white {a : Position} {k r : Nat} (g : a.Good k r) :
    a.q.view.Good a.W a.B := g.core.white

def initial (B W : Nat) : Position :=
  let v := WordsFinal.Sparse.initial B W
  ⟨B,W,v.p,v.q,Boundaries.pack v.m⟩

theorem initial_ok {B W k : Nat} (h : Seg.ample B W k = true) :
    (initial B W).Good k 0 :=
  let ok := WordsFinal.Sparse.initial_ok h
  ⟨ok.core,Boundaries.pack_ok ok.masks⟩

def quickPlay (a : Position) (b w : Nat) : Position :=
  let x := Words.hits b
  let y := Words.hits w
  let drop := x.merge y
  let keep := drop.invert
  ⟨a.B ||| bit b, a.W ||| bit w, a.p.update keep (drop.delta y),
    a.q.update keep (drop.delta x),a.m.play b w⟩

def quickHide (a : Position) (w : Nat) : Position :=
  let y := Words.hits w
  let keep := y.invert
  ⟨a.B,a.W ||| bit w,a.p.block keep,a.q.update keep y,a.m.hide w⟩

theorem Good.quickStep {a : Position} {k r b w : Nat} (g : a.Good (k+1) r)
    (v : Vacant a.B a.W b) (t : Vacant (a.B ||| bit b) a.W w) :
    (a.quickPlay b w).Good k r := by
  refine ⟨g.core.quickStep v t,?_⟩
  simp only [quickPlay,Boundaries.play_eq _ v.1 t.1]
  exact Seg.Filters.advance_good g.masks v.1 t.1

theorem Good.quickShift {a : Position} {k r w : Nat} (g : a.Good (k+1) r)
    (v : Vacant a.B a.W w) : (a.quickHide w).Good k (r+1) := by
  refine ⟨g.core.quickShift v,?_⟩
  simp only [quickHide,Boundaries.hide_eq _ v.1]
  exact Seg.Filters.hide_good g.masks v.1

end Position
end Renju.Lower.WordsDirect
