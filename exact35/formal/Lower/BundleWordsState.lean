import Lower.BundleWords

/-! Each bucket remains in native words across moves. Accessors decode
one bucket on demand. The view functions are for the correctness proofs
or callers that actually require every bucket. -/
namespace Renju.Lower.Words

def Matches (x : Mask) (v : Nat) : Prop :=
  ∀ i, i < 900 → x.view.testBit i = v.testBit i

theorem Matches.merge {x y : Mask} {m n : Nat} (a : Matches x m) (b : Matches y n) :
    Matches (x.merge y) (m ||| n) := by
  intro i hi
  rw [Mask.merge_bit hi,Nat.testBit_or,a i hi,b i hi]

theorem Matches.delta {x y : Mask} {m n : Nat} (a : Matches x m) (b : Matches y n) :
    Matches (x.delta y) (m ^^^ n) := by
  intro i hi
  rw [Mask.delta_bit hi,Nat.testBit_xor,a i hi,b i hi]

theorem Matches.invert {x : Mask} {m : Nat} (a : Matches x m) :
    Matches x.invert (Seg.Position.allWindows ^^^ m) := by
  intro i hi
  rw [Mask.invert_bit hi,Seg.Position.keep_bit hi,a i hi]

def hits (b : Nat) : Mask :=
  (((Array.range 225).map fun j => Mask.pack (Seg.touched j))[b]?).getD default

theorem hits_ok {b : Nat} (h : b < 225) : Matches (hits b) (Seg.touched b) := by
  have eq : hits b = Mask.pack (Seg.touched b) := by simp [hits,h]
  intro i hi
  rw [eq,Mask.pack_bit hi]

structure Hist where
  rawZ : Mask
  rawO : Mask
  rawT : Mask
  rawH : Mask
  rawF : Mask
  deriving Inhabited

namespace Hist

@[inline] def z (s : Hist) : Nat := s.rawZ.view
@[inline] def o (s : Hist) : Nat := s.rawO.view
@[inline] def t (s : Hist) : Nat := s.rawT.view
@[inline] def h (s : Hist) : Nat := s.rawH.view
@[inline] def f (s : Hist) : Nat := s.rawF.view

@[inline] def top (s : Hist) : Seg.Hist := ⟨0,0,0,0,s.f⟩
@[inline] def high (s : Hist) : Seg.Hist := ⟨0,0,0,s.h,s.f⟩
@[inline] def active (s : Hist) : Seg.Hist := ⟨0,0,s.t,s.h,s.f⟩
@[inline] def view (s : Hist) : Seg.Hist := ⟨s.z,s.o,s.t,s.h,s.f⟩

def pack (s : Seg.Hist) : Hist :=
  ⟨Mask.pack s.z,Mask.pack s.o,Mask.pack s.t,Mask.pack s.h,Mask.pack s.f⟩

theorem pack_ok (s : Seg.Hist) : Seg.Position.Eq900 (pack s).view s := by
  intro i hi j hj
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;>
    simp only [Seg.Hist.get,view,z,o,t,h,f,pack,Mask.pack_bit hi]

def update (s : Hist) (keep hit : Mask) : Hist :=
  ⟨s.rawZ.block keep,Mask.promote s.rawZ s.rawO keep hit,
    Mask.promote s.rawO s.rawT keep hit,Mask.promote s.rawT s.rawH keep hit,
    Mask.promote s.rawH s.rawF keep hit⟩

def block (s : Hist) (keep : Mask) : Hist :=
  ⟨s.rawZ.block keep,s.rawO.block keep,s.rawT.block keep,
    s.rawH.block keep,s.rawF.block keep⟩

theorem update_ok (s : Hist) {k t : Mask} {m n : Nat} (keep : Matches k m)
    (hit : Matches t n) :
    Seg.Position.Eq900 (s.update k t).view (Seg.Position.advanceMask s.view m n) := by
  intro i hi j hj
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;>
    simp only [Seg.Hist.get,view,z,o,Hist.t,h,f,update,Seg.Position.advanceMask,
      Nat.testBit_and,Nat.testBit_or,Mask.block_bit hi,Mask.promote_bit hi,
      keep i hi,hit i hi]

theorem block_ok (s : Hist) {k : Mask} {m : Nat} (keep : Matches k m) :
    Seg.Position.Eq900 (s.block k).view (Seg.Position.onlyMask s.view m) := by
  intro i hi j hj
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;>
    simp only [Seg.Hist.get,view,z,o,t,h,f,block,Seg.Position.onlyMask,
      Nat.testBit_and,Mask.block_bit hi,keep i hi]

end Hist

structure Position where
  B : Nat
  W : Nat
  p : Hist
  q : Hist
  deriving Inhabited

namespace Position

@[inline] def view (a : Position) : Seg.Position := ⟨a.B,a.W,a.p.view,a.q.view⟩

def pack (a : Seg.Position) : Position :=
  ⟨a.B,a.W,Hist.pack a.p,Hist.pack a.q⟩

def Good (a : Position) (k r : Nat) : Prop := a.view.Good k r

theorem Good.width {a : Position} {k r : Nat} (g : a.Good k r) :
    Seg.Width a.B a.W k r := Seg.Position.Good.width g

theorem Good.black {a : Position} {k r : Nat} (g : a.Good k r) :
    a.p.view.Good a.B a.W := Seg.Position.Good.black g

theorem Good.white {a : Position} {k r : Nat} (g : a.Good k r) :
    a.q.view.Good a.W a.B := Seg.Position.Good.white g

theorem pack_ok {a : Seg.Position} {k r : Nat} (g : a.Good k r) :
    (pack a).Good k r :=
  ⟨g.width,(Hist.pack_ok a.p).good g.black,(Hist.pack_ok a.q).good g.white⟩

def initial (B W : Nat) : Position := pack (Seg.Position.initial B W)

theorem initial_ok {B W k : Nat} (h : Seg.ample B W k = true) :
    (initial B W).Good k 0 := pack_ok (Seg.Position.initial_ok h)

def quickPlay (a : Position) (b w : Nat) : Position :=
  let x := hits b
  let y := hits w
  let drop := x.merge y
  let keep := drop.invert
  ⟨a.B ||| bit b, a.W ||| bit w, a.p.update keep (drop.delta y),
    a.q.update keep (drop.delta x)⟩

def quickHide (a : Position) (w : Nat) : Position :=
  let y := hits w
  let keep := y.invert
  ⟨a.B,a.W ||| bit w,a.p.block keep,a.q.update keep y⟩

theorem Good.quickStep {a : Position} {k r b w : Nat} (g : a.Good (k+1) r)
    (v : Vacant a.B a.W b) (t : Vacant (a.B ||| bit b) a.W w) :
    (a.quickPlay b w).Good k r := by
  have old := Seg.Position.Good.quickStep g v t
  have x := hits_ok v.1
  have y := hits_ok t.1
  have drop := x.merge y
  exact ⟨old.width,(a.p.update_ok drop.invert (drop.delta y)).good old.black,
    (a.q.update_ok drop.invert (drop.delta x)).good old.white⟩

theorem Good.quickShift {a : Position} {k r w : Nat} (g : a.Good (k+1) r)
    (v : Vacant a.B a.W w) : (a.quickHide w).Good k (r+1) := by
  have old := Seg.Position.Good.quickShift g v
  have y := hits_ok v.1
  exact ⟨old.width,(a.p.block_ok y.invert).good old.black,(a.q.update_ok y.invert y).good old.white⟩

end Position
end Renju.Lower.Words
