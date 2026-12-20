import Lower.BundleWordsDirectViews

/-! Four words are enough for every on-board cell. Only the first 225
bits matter when computing candidate replies against a vacant-cell mask. -/
namespace Renju.Lower.WordsDirect

structure Cells where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  deriving Inhabited

namespace Cells
open Words (Mask)

@[inline] def zero : Cells := ⟨0,0,0,0⟩

@[inline] def join (x y : Cells) : Cells :=
  ⟨x.a ||| y.a,x.b ||| y.b,x.c ||| y.c,x.d ||| y.d⟩

@[inline] def keep (x y : Cells) : Cells :=
  ⟨x.a &&& y.a,x.b &&& y.b,x.c &&& y.c,x.d &&& y.d⟩

private def pad (x : Cells) : Mask := ⟨x.a,x.b,x.c,x.d,0,0,0,0,0,0,0,0,0,0,0⟩

def out (x : Cells) : Nat :=
  Mask.chunk (Mask.chunk (Mask.chunk x.a.toNat x.b 1) x.c 2) x.d 3

private theorem chunk_first (v : UInt64) : Mask.chunk 0 v 0 = v.toNat := by
  by_cases h : v = 0 <;> simp [Mask.chunk,h]

private theorem pad_view (x : Cells) : x.out = x.pad.view := by
  simp only [out,pad,Mask.view,chunk_first]
  rfl

theorem join_out (x y : Cells) {i : Nat} (hi : i < 225) :
    (x.join y).out.testBit i = (x.out.testBit i || y.out.testBit i) := by
  rw [pad_view,pad_view,pad_view]
  have eq : (x.join y).pad = x.pad.merge y.pad := by
    simp [pad,join,Mask.merge,Mask.build,Mask.get]
  exact eq ▸ Mask.merge_bit (by omega) _ _

theorem keep_out (x y : Cells) {i : Nat} (hi : i < 225) :
    (x.keep y).out.testBit i = (x.out.testBit i && y.out.testBit i) := by
  rw [pad_view,pad_view,pad_view]
  have eq : (x.keep y).pad = x.pad.block y.pad := by
    simp [pad,keep,Mask.block,Mask.build,Mask.get]
  exact eq ▸ Mask.block_bit (by omega) _ _

def pack (n : Nat) : Cells :=
  ⟨UInt64.ofNat n,UInt64.ofNat (n >>> 64),UInt64.ofNat (n >>> 128),UInt64.ofNat (n >>> 192)⟩

theorem pack_out (n : Nat) {i : Nat} (hi : i < 225) :
    (pack n).out.testBit i = n.testBit i := by
  have small : i < 900 := by omega
  rw [pad_view,Mask.view_bit small,← Mask.pack_bit small n,Mask.view_bit small]
  have eq : (pack n).pad.get (i/64) = (Mask.pack n).get (i/64) := by
    have e : i/64 = 0 ∨ i/64 = 1 ∨ i/64 = 2 ∨ i/64 = 3 := by omega
    rcases e with e|e|e|e <;> rw [e] <;> simp [pad,pack,Mask.pack,Mask.build,Mask.get]
  rw [eq]

private def table : Array Cells :=
  (Array.range 900).map fun i => pack (Seg.line i).cells

@[inline] def atWindow (i : Nat) : Cells := table[i]?.getD zero

theorem window_out {j : Nat} (hj : j < 900) {i : Nat} (hi : i < 225) :
    (atWindow j).out.testBit i = (Seg.line j).cells.testBit i := by
  have eq : atWindow j = pack (Seg.line j).cells := by simp [atWindow,table,hj]
  rw [eq,pack_out _ hi]

end Cells
end Renju.Lower.WordsDirect
