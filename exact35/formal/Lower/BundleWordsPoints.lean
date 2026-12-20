import Lower.BundleVisit

/-! Visit a 225-point mask in ascending order. Local extraction of the
least set bit avoids shifting or copying a large integer after each move. -/
namespace Renju.Lower.BoardVisit

abbrev Read := Nat → Nat → Option Nat

@[inline] def clear (w : UInt64) : UInt64 := w &&& (w-1)
@[inline] def least (w : UInt64) : Nat := (w ^^^ clear w).log2.toNat

theorem clear_ok (w : UInt64) : (clear w).toNat = Bundle.dropFirst w.toNat := by
  by_cases eq : w = 0
  · subst w; rfl
  have nz : w.toNat ≠ 0 := fun h => eq (UInt64.toNat_inj.mp h)
  have le : w.toNat < 2^64 := w.toFin.isLt
  rw [clear,UInt64.toNat_and,UInt64.toNat_sub]
  change w.toNat &&& ((2^64 - 1 + w.toNat) % (2^64)) = _
  rw [show 2^64 - 1 + w.toNat = w.toNat-1+2^64 by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
  rfl

theorem least_ok (w : UInt64) : least w = Bundle.first w.toNat := by
  change (w ^^^ clear w).toNat.log2 = _
  rw [UInt64.toNat_xor,clear_ok]
  rfl

@[specialize] private def lane (read : Read) (base : Nat) : Nat → UInt64 → Nat → Option Nat
  | 0, w, c => if w == 0 then some c else none
  | n+1, w, c =>
    if w == 0 then some c else
    let rest := clear w
    match read (base + (w ^^^ rest).log2.toNat) c with
    | some d => lane read base n rest d
    | none => none

private theorem checked {read : Read} {base n c d b : Nat} {w : UInt64}
    (ok : lane read base n w c = some d) (hit : w.toNat.testBit b = true) :
    ∃ i j, read (base+b) i = some j := by
  have nz : w ≠ 0 := by intro h; simp [h] at hit
  induction n generalizing w c with
  | zero => simp [lane,nz] at ok
  | succ n ih =>
    simp only [lane,beq_iff_eq,nz,ite_false] at ok
    split at ok
    · rename_i j step
      have ne : w.toNat ≠ 0 := fun h => nz (UInt64.toNat_inj.mp h)
      obtain ⟨_,lo⟩ := Bundle.first_spec ne
      rcases Nat.eq_or_lt_of_le (lo b hit) with e|lt
      · subst b
        rw [← least_ok]
        exact ⟨c,j,step⟩
      have h : (clear w).toNat.testBit b = true := by
        rw [clear_ok,Bundle.after_first ne]
        exact ⟨hit,lt⟩
      exact ih ok h (by intro z; simp [z] at h)
    contradiction

@[specialize] private def blocks (read : Read) : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, c => some c
  | n+1, m, base, c =>
    if m == 0 then some c else
    match lane read base 64 (UInt64.ofNat m) c with
    | some d => blocks read n (m >>> 64) (base+64) d
    | none => none

private theorem blocks_ok {read : Read} {base n m c d b : Nat}
    (ok : blocks read n m base c = some d) (small : b < 64*n)
    (hit : m.testBit b = true) : ∃ i j, read (base+b) i = some j := by
  induction n generalizing m base c b with
  | zero => omega
  | succ n ih =>
    have nz : m ≠ 0 := by intro h; simp [h] at hit
    simp only [blocks,beq_iff_eq,nz,ite_false] at ok
    split at ok
    · rename_i j h
      by_cases hi : b < 64
      · exact checked h (by
          rw [UInt64.toNat_ofNat',Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
          exact hit)
      have t : (m >>> 64).testBit (b-64) = true := by
        rw [Nat.testBit_shiftRight,show 64+(b-64)=b by omega]
        exact hit
      have tail := ih ok (by omega) t
      rwa [show base+64+(b-64)=base+b by omega] at tail
    contradiction

@[inline] def run (read : Read) (m c : Nat) : Option Nat := blocks read 4 m 0 c

theorem sound {read : Read} {m c d b : Nat}
    (ok : run read m c = some d) (small : b < 225) (hit : m.testBit b = true) :
    ∃ i j, read b i = some j := by
  have h := blocks_ok (read := read) (n := 4) (base := 0) ok (by omega) hit
  simpa using h

end Renju.Lower.BoardVisit
