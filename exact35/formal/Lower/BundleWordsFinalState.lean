import Lower.BundleWordsState
import Lower.StraightMasks

/-! A position shares the two edge-condition masks between all terminal
rules. Ordinary updates require only the points added by this reply. -/
namespace Renju.Lower.WordsFinal

structure Position where
  B : Nat
  W : Nat
  p : Words.Hist
  q : Words.Hist
  m : Seg.Filters.Active
  deriving Inhabited

namespace Position

@[inline] def base (a : Position) : Words.Position := ⟨a.B,a.W,a.p,a.q⟩

structure Good (a : Position) (k r : Nat) : Prop where
  core : a.base.Good k r
  masks : Seg.Filters.Good a.m a.B a.W

theorem Good.width {a : Position} {k r : Nat} (g : a.Good k r) :
    Seg.Width a.B a.W k r := g.core.width

theorem Good.black {a : Position} {k r : Nat} (g : a.Good k r) :
    a.p.view.Good a.B a.W := g.core.black

theorem Good.white {a : Position} {k r : Nat} (g : a.Good k r) :
    a.q.view.Good a.W a.B := g.core.white

def initial (B W : Nat) : Position :=
  let v := Words.Position.initial B W
  ⟨B,W,v.p,v.q,Seg.Filters.init B W⟩

theorem initial_ok {B W k : Nat} (h : Seg.ample B W k = true) :
    (initial B W).Good k 0 := ⟨Words.Position.initial_ok h,Seg.Filters.init_good B W⟩

def quickPlay (a : Position) (b w : Nat) : Position :=
  let x := Words.hits b
  let y := Words.hits w
  let drop := x.merge y
  let keep := drop.invert
  ⟨a.B ||| bit b, a.W ||| bit w, a.p.update keep (drop.delta y),
    a.q.update keep (drop.delta x),Seg.Filters.advance a.m b w⟩

def quickHide (a : Position) (w : Nat) : Position :=
  let y := Words.hits w
  let keep := y.invert
  ⟨a.B,a.W ||| bit w,a.p.block keep,a.q.update keep y,Seg.Filters.hide a.m w⟩

theorem Good.quickStep {a : Position} {k r b w : Nat} (g : a.Good (k+1) r)
    (v : Vacant a.B a.W b) (t : Vacant (a.B ||| bit b) a.W w) :
    (a.quickPlay b w).Good k r :=
  ⟨g.core.quickStep v t,Seg.Filters.advance_good g.masks v.1 t.1⟩

theorem Good.quickShift {a : Position} {k r w : Nat} (g : a.Good (k+1) r)
    (v : Vacant a.B a.W w) : (a.quickHide w).Good k (r+1) :=
  ⟨g.core.quickShift v,Seg.Filters.hide_good g.masks v.1⟩

end Position
end Renju.Lower.WordsFinal
