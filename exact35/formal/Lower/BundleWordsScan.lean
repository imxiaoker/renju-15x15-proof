import Lower.BundleWordsBlock

/-! Iterate only the nonzero bits of each UInt64. The lane offset and
local bit number are combined once per window, without a 900-bit shift. -/
namespace Renju.Lower.Words.Mask

private theorem msb (w : UInt64) : w.log2.toNat = w.toNat.log2 := rfl

private theorem log_bound {w : UInt64} (ne : w ≠ 0) : w.toNat.log2 < 64 := by
  have nz : w.toNat ≠ 0 := fun h => ne (UInt64.toNat_inj.mp h)
  exact (Nat.log2_lt nz).mpr w.toFin.isLt

private theorem tail_nat {w : UInt64} (ne : w ≠ 0) :
    (w ^^^ (1 <<< w.log2)).toNat = w.toNat ^^^ bit w.toNat.log2 := by
  have lt := log_bound ne
  rw [UInt64.toNat_xor,UInt64.toNat_shiftLeft,msb,Nat.mod_eq_of_lt lt]
  have bound : 1 <<< w.toNat.log2 < 2^64 := by
    rw [Nat.shiftLeft_eq,Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) lt
  change w.toNat ^^^ ((1 <<< w.toNat.log2) % (2^64)) = _
  rw [Nat.mod_eq_of_lt bound]
  rfl

private theorem tail_iff {w : UInt64} (ne : w ≠ 0) {i : Nat} :
    (w ^^^ (1 <<< w.log2)).toNat.testBit i = true ↔
      w.toNat.testBit i = true ∧ i ≠ w.toNat.log2 := by
  have nz : w.toNat ≠ 0 := fun h => ne (UInt64.toNat_inj.mp h)
  rw [tail_nat ne]
  by_cases e : i = w.toNat.log2
  · subst i; simp [Nat.testBit_xor,Nat.testBit_log2 nz]
  simp [Nat.testBit_xor,e,Ne.symm e]

private theorem bound_of_mem {q i : Nat} (h : q.testBit i = true) : i ≤ q.log2 := by
  have nz : q ≠ 0 := by intro e; simp [e] at h
  exact Nat.le_of_not_gt fun gt =>
    Bool.false_ne_true ((Nat.testBit_lt_two_pow ((Nat.log2_lt nz).mp gt)).symm.trans h)

@[specialize] private def lane {α : Type} (step : Nat → α → α) (base : Nat) :
    Nat → UInt64 → α → α
  | 0, _, a => a
  | n+1, w, a =>
    if w == 0 then a else
    let t := w.log2
    let i := base + t.toNat
    lane step base n (w ^^^ (1 <<< t)) (if i < 900 then step i a else a)

private theorem lane_iff {α : Type} {P : α → Prop} {Q : Nat → Prop}
    {step : Nat → α → α} (ok : ∀ i a, P (step i a) ↔ P a ∧ Q i)
    (base n : Nat) (w : UInt64) (a : α)
    (bound : ∀ i, w.toNat.testBit i = true → i < n) :
    P (lane step base n w a) ↔ P a ∧
      ∀ i, w.toNat.testBit i = true → base+i < 900 → Q (base+i) := by
  induction n generalizing w a with
  | zero =>
    rw [lane]
    exact ⟨fun h => ⟨h,fun i t => False.elim (Nat.not_lt_zero i (bound i t))⟩,And.left⟩
  | succ n ih =>
    by_cases ne : w = 0
    · subst w; simp [lane]
    have nz : w.toNat ≠ 0 := fun h => ne (UInt64.toNat_inj.mp h)
    have top := Nat.testBit_log2 nz
    have next : ∀ i, (w ^^^ (1 <<< w.log2)).toNat.testBit i = true → i < n := by
      intro i t
      obtain ⟨b,d⟩ := (tail_iff ne).mp t
      have le := bound_of_mem b
      have := bound _ top
      omega
    rw [lane]
    simp only [beq_iff_eq,ne,ite_false]
    rw [ih _ _ next]
    have chosen (i : Nat) :
        P (if i < 900 then step i a else a) ↔ P a ∧ (i < 900 → Q i) := by
      by_cases h : i < 900 <;> simp [h,ok]
    rw [chosen,msb]
    constructor
    · rintro ⟨⟨pa,t⟩,rest⟩
      refine ⟨pa,fun i h hi => ?_⟩
      by_cases e : i = w.toNat.log2
      · subst i; exact t hi
      exact rest i ((tail_iff ne).mpr ⟨h,e⟩) hi
    · rintro ⟨pa,all⟩
      exact ⟨⟨pa,all _ top⟩,fun i t => all i ((tail_iff ne).mp t).1⟩

private def lanes {α : Type} (s : Mask) (step : Nat → α → α) : Nat → α → α
  | 0, a => a
  | j+1, a => lane step (64*j) 64 (s.get j) (lanes s step j a)

private theorem lanes_iff {α : Type} {P : α → Prop} {Q : Nat → Prop}
    {step : Nat → α → α} (ok : ∀ i a, P (step i a) ↔ P a ∧ Q i)
    (s : Mask) (n : Nat) (a : α) :
    P (lanes s step n a) ↔ P a ∧
      ∀ i, i/64 < n → i < 900 → (s.get (i/64)).toNat.testBit (i%64) = true → Q i := by
  induction n with
  | zero => simp [lanes]
  | succ n ih =>
    have bound (i : Nat) (u : (s.get n).toNat.testBit i = true) : i < 64 := by
      have nz : s.get n ≠ 0 := by intro h; simp [h] at u
      exact Nat.lt_of_le_of_lt (bound_of_mem u) (log_bound nz)
    rw [lanes,lane_iff ok _ _ _ _ bound,ih]
    constructor
    · rintro ⟨⟨pa,old⟩,this⟩
      refine ⟨pa,fun i l hi mem => ?_⟩
      by_cases e : i/64 = n
      · rw [e] at mem
        have hit := this _ mem (by omega)
        rwa [show 64*n+i%64 = i by omega] at hit
      exact old _ (by omega) hi mem
    · rintro ⟨pa,all⟩
      refine ⟨⟨pa,fun i h => all i (by omega)⟩,?_⟩
      intro i h hi
      have lt := bound i h
      exact all _ (by omega) hi (by
        rw [show (64*n+i)/64 = n by omega,show (64*n+i)%64 = i by omega]
        exact h)

@[inline] def fold {α : Type} (s : Mask) (step : Nat → α → α) (init : α) : α :=
  let a0 := lane step 0 64 s.w0 init
  let a1 := lane step 64 64 s.w1 a0
  let a2 := lane step 128 64 s.w2 a1
  let a3 := lane step 192 64 s.w3 a2
  let a4 := lane step 256 64 s.w4 a3
  let a5 := lane step 320 64 s.w5 a4
  let a6 := lane step 384 64 s.w6 a5
  let a7 := lane step 448 64 s.w7 a6
  let a8 := lane step 512 64 s.w8 a7
  let a9 := lane step 576 64 s.w9 a8
  let a10 := lane step 640 64 s.w10 a9
  let a11 := lane step 704 64 s.w11 a10
  let a12 := lane step 768 64 s.w12 a11
  let a13 := lane step 832 64 s.w13 a12
  let a14 := lane step 896 64 s.w14 a13
  a14

theorem fold_iff {α : Type} {P : α → Prop} {Q : Nat → Prop}
    {step : Nat → α → α} (ok : ∀ i a, P (step i a) ↔ P a ∧ Q i)
    (s : Mask) (a : α) :
    P (s.fold step a) ↔ P a ∧ ∀ i, i < 900 → s.view.testBit i = true → Q i := by
  change P (lanes s step 15 a) ↔ _
  rw [lanes_iff ok]
  exact and_congr_right fun _ =>
    ⟨fun t i h v => t _ (by omega) h ((view_bit h s).symm ▸ v),
     fun t i _ h v => t _ h ((view_bit h s).trans v)⟩

@[inline] def scan (s : Mask) (f : Nat → Nat) : Nat :=
  s.fold (fun i a => a ||| f i) 0

theorem scan_eq (s : Mask) (f : Nat → Nat) : s.scan f = Bundle.scan s.view f := by
  apply Nat.eq_of_testBit_eq
  intro x
  rw [Bool.eq_iff_iff]
  have h := fold_iff (P := fun a : Nat => a.testBit x = false)
    (Q := fun i => (f i).testBit x = false)
    (step := fun i a => a ||| f i)
    (fun i a => by simp only [Nat.testBit_or,Bool.or_eq_false_iff]) s 0
  rw [← Bool.not_eq_false,← Bool.not_eq_false (b := (Bundle.scan s.view f).testBit x)]
  simp only [scan,h,Nat.zero_testBit,true_and,Bundle.scan_clear]

def project (s : Mask) : Nat := s.scan Bundle.windows

theorem project_eq (s : Mask) : s.project = Bundle.project s.view := scan_eq _ _

end Renju.Lower.Words.Mask
