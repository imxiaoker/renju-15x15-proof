import Lower.BundleFast

/-! A window mask fits into fifteen native words. The last sixty bits
are outside the 900-window domain and no theorem relies on their value.
Decoding skips zero words and is kept off the transition path. -/
namespace Renju.Lower.Words

structure Mask where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  w5 : UInt64
  w6 : UInt64
  w7 : UInt64
  w8 : UInt64
  w9 : UInt64
  w10 : UInt64
  w11 : UInt64
  w12 : UInt64
  w13 : UInt64
  w14 : UInt64
  deriving Inhabited

namespace Mask

@[inline] def build (f : Nat → UInt64) : Mask :=
  ⟨f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,f 11,f 12,f 13,f 14⟩

@[inline] def get (s : Mask) : Nat → UInt64
  | 0 => s.w0
  | 1 => s.w1
  | 2 => s.w2
  | 3 => s.w3
  | 4 => s.w4
  | 5 => s.w5
  | 6 => s.w6
  | 7 => s.w7
  | 8 => s.w8
  | 9 => s.w9
  | 10 => s.w10
  | 11 => s.w11
  | 12 => s.w12
  | 13 => s.w13
  | 14 => s.w14
  | _ => 0

theorem get_build {i : Nat} (hi : i < 15) (f : Nat → UInt64) :
    (build f).get i = f i := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def pack (m : Nat) := build fun i => UInt64.ofNat (m >>> (64*i))

@[inline] def chunk (out : Nat) (x : UInt64) (j : Nat) : Nat :=
  if x == 0 then out else out ||| (x.toNat <<< (64*j))

private def decode (s : Mask) : Nat → Nat
  | 0 => 0
  | j+1 => chunk (decode s j) (s.get j) j

/-- Sparse conversion to the ordinary bit mask. -/
def view (s : Mask) : Nat :=
  let a0 := chunk 0 s.w0 0
  let a1 := chunk a0 s.w1 1
  let a2 := chunk a1 s.w2 2
  let a3 := chunk a2 s.w3 3
  let a4 := chunk a3 s.w4 4
  let a5 := chunk a4 s.w5 5
  let a6 := chunk a5 s.w6 6
  let a7 := chunk a6 s.w7 7
  let a8 := chunk a7 s.w8 8
  let a9 := chunk a8 s.w9 9
  let a10 := chunk a9 s.w10 10
  let a11 := chunk a10 s.w11 11
  let a12 := chunk a11 s.w12 12
  let a13 := chunk a12 s.w13 13
  let a14 := chunk a13 s.w14 14
  a14

private theorem view_eq (s : Mask) : s.view = decode s 15 := rfl

private theorem chunk_bit (out i j : Nat) (x : UInt64) :
    (chunk out x j).testBit i =
      (out.testBit i || (decide (i/64 = j) && x.toNat.testBit (i%64))) := by
  by_cases z : x = 0
  · subst x; simp [chunk]
  simp only [chunk,beq_iff_eq,z,ite_false,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases e : i/64 = j
  · rw [decide_eq_true e,decide_eq_true (show i ≥ 64*j by omega),
        show i-64*j = i%64 by omega]
  rw [decide_eq_false e]
  by_cases l : i ≥ 64*j
  · have small : x.toNat < 2^64 := x.toFin.isLt
    have high : x.toNat < 2^(i-64*j) :=
      Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow high]
  · simp [l]

private theorem decode_bit (s : Mask) (i n : Nat) :
    (decode s n).testBit i =
      (decide (i/64 < n) && (s.get (i/64)).toNat.testBit (i%64)) := by
  induction n with
  | zero => simp [decode]
  | succ n ih =>
    rw [decode,chunk_bit,ih]
    by_cases e : i/64 = n
    · simp [e]
    have : i/64 < n+1 ↔ i/64 < n := by omega
    simp [e,this]

theorem view_bit {i : Nat} (hi : i < 900) (s : Mask) :
    s.view.testBit i = (s.get (i/64)).toNat.testBit (i%64) := by
  rw [view_eq,decode_bit,decide_eq_true (show i/64 < 15 by omega),Bool.true_and]

theorem pack_bit {i : Nat} (hi : i < 900) (m : Nat) :
    (pack m).view.testBit i = m.testBit i := by
  rw [view_bit hi,pack,get_build (by omega),UInt64.toNat_ofNat',Nat.testBit_mod_two_pow,
    decide_eq_true (show i%64 < 64 by omega),Bool.true_and,Nat.testBit_shiftRight,
    show 64*(i/64)+i%64 = i by omega]

@[inline] def merge (x y : Mask) : Mask := build fun j => x.get j ||| y.get j
@[inline] def delta (x y : Mask) : Mask := build fun j => x.get j ^^^ y.get j
@[inline] def invert (x : Mask) : Mask := build fun j => x.get j ^^^ 0xffffffffffffffff
@[inline] def block (x keep : Mask) : Mask := build fun j => x.get j &&& keep.get j

def promote (low high keep hit : Mask) : Mask :=
  build fun j => (high.get j &&& keep.get j) ||| (low.get j &&& hit.get j)

theorem merge_bit {i : Nat} (hi : i < 900) (x y : Mask) :
    (merge x y).view.testBit i = (x.view.testBit i || y.view.testBit i) := by
  simp only [view_bit hi,merge,get_build (show i/64 < 15 by omega),UInt64.toNat_or,
    Nat.testBit_or]

theorem delta_bit {i : Nat} (hi : i < 900) (x y : Mask) :
    (delta x y).view.testBit i = (x.view.testBit i ^^ y.view.testBit i) := by
  simp only [view_bit hi,delta,get_build (show i/64 < 15 by omega),UInt64.toNat_xor,
    Nat.testBit_xor]

theorem invert_bit {i : Nat} (hi : i < 900) (x : Mask) :
    (invert x).view.testBit i = !x.view.testBit i := by
  have ones : (0xffffffffffffffff : UInt64).toNat = 2^64 - 1 := by decide
  simp only [view_bit hi,invert,get_build (show i/64 < 15 by omega),UInt64.toNat_xor,
    Nat.testBit_xor,ones,Nat.testBit_two_pow_sub_one,decide_eq_true (show i%64 < 64 by omega)]
  simp

theorem block_bit {i : Nat} (hi : i < 900) (x k : Mask) :
    (block x k).view.testBit i = (x.view.testBit i && k.view.testBit i) := by
  simp only [view_bit hi,block,get_build (show i/64 < 15 by omega),UInt64.toNat_and,
    Nat.testBit_and]

theorem promote_bit {i : Nat} (hi : i < 900) (l h k t : Mask) :
    (promote l h k t).view.testBit i =
      ((h.view.testBit i && k.view.testBit i) || (l.view.testBit i && t.view.testBit i)) := by
  simp only [view_bit hi,promote,get_build (show i/64 < 15 by omega),UInt64.toNat_and,
    UInt64.toNat_or,Nat.testBit_and,Nat.testBit_or]

end Mask
end Renju.Lower.Words
