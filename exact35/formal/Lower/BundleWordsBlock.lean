import Lower.BundleWordsState

/-! Intersection and emptiness testing directly on the fifteen UInt64
words. The statements here also cover the unused top sixty bits. -/
namespace Renju.Lower.Words.Mask

private def assemble (s : Mask) : Nat → Nat
  | 0 => 0
  | j+1 => chunk (assemble s j) (s.get j) j

private theorem part_bit (out i j : Nat) (x : UInt64) :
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

private theorem assemble_bit (s : Mask) (i n : Nat) :
    (assemble s n).testBit i =
      (decide (i/64 < n) && (s.get (i/64)).toNat.testBit (i%64)) := by
  induction n with
  | zero => simp [assemble]
  | succ n ih =>
    rw [assemble,part_bit,ih]
    by_cases e : i/64 = n
    · simp [e]
    have : i/64 < n+1 ↔ i/64 < n := by omega
    simp [e,this]


theorem view_any (s : Mask) (i : Nat) :
    s.view.testBit i = (decide (i/64 < 15) && (s.get (i/64)).toNat.testBit (i%64)) := by
  change (assemble s 15).testBit i = _
  exact assemble_bit s i 15

theorem block_view (s t : Mask) : (s.block t).view = s.view &&& t.view := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [view_any,Nat.testBit_and]
  by_cases h : i/64 < 15
  · simp only [h,decide_true,Bool.true_and,block,get_build h,UInt64.toNat_and,Nat.testBit_and]
  simp [h]

theorem block_pack (s : Mask) (t : Nat) : (s.block (pack t)).view = s.view &&& t := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [block_view,Nat.testBit_and,Nat.testBit_and,view_any s,view_any (pack t)]
  by_cases h : i/64 < 15
  · rw [decide_eq_true h,Bool.true_and,Bool.true_and,pack,get_build h,
      UInt64.toNat_ofNat',Nat.testBit_mod_two_pow,decide_eq_true (show i%64 < 64 by omega),
      Bool.true_and,Nat.testBit_shiftRight,show 64*(i/64)+i%64 = i by omega]
  simp [h]

private def combined (s : Mask) : Nat → UInt64
  | 0 => 0
  | j+1 => combined s j ||| s.get j

@[inline] def isEmpty (s : Mask) : Bool :=
  (0 ||| s.w0 ||| s.w1 ||| s.w2 ||| s.w3 ||| s.w4 ||| s.w5 ||| s.w6 ||| s.w7 ||| s.w8 ||| s.w9 ||| s.w10 ||| s.w11 ||| s.w12 ||| s.w13 ||| s.w14) == 0

private theorem chunk_empty (v j : Nat) (x : UInt64) :
    chunk v x j = 0 ↔ v = 0 ∧ x = 0 := by
  by_cases z : x = 0
  · simp [chunk,z]
  have nz : x.toNat ≠ 0 := fun e => z (UInt64.toNat_inj.mp e)
  have ne : x.toNat <<< (64*j) ≠ 0 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_ne_zero nz (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  simp [chunk,z,Nat.or_eq_zero_iff,ne]

private theorem combined_eq (s : Mask) (n : Nat) :
    combined s n = 0 ↔ assemble s n = 0 := by
  induction n with
  | zero => simp [combined,assemble]
  | succ n ih =>
    rw [combined,assemble,chunk_empty,← ih]
    generalize combined s n = a
    generalize s.get n = b
    rw [← UInt64.toNat_inj,UInt64.toNat_or,UInt64.toNat_zero,Nat.or_eq_zero_iff]
    simp only [← UInt64.toNat_inj,UInt64.toNat_zero]

theorem isEmpty_eq (s : Mask) : s.isEmpty = (s.view == 0) := by
  apply Bool.eq_iff_iff.mpr
  change (combined s 15 == 0) = true ↔ (assemble s 15 == 0) = true
  rw [beq_iff_eq,beq_iff_eq,combined_eq]

end Renju.Lower.Words.Mask
