import Renju.Bits

/-!
# Finishing against one or two choices of White

Masks denote sets of cells. A nonempty mask contributes its highest set bit.
XOR with that bit removes just this point. If White can occupy it, we
use a surviving point of the remaining mask. No count of unplayed points
or choice of a representative reply is assumed.
-/
namespace Renju

private theorem outside_fixed {F W i : Nat} (h : F &&& W = 0)
    (hi : F.testBit i = true) : W.testBit i = false := by
  have t := congrArg (fun n : Nat => n.testBit i) h
  simpa [Nat.testBit_and, hi] using t

private theorem tail_member {F b : Nat} (hn : F ≠ 0)
    (h : (F ^^^ bit F.log2).testBit b = true) :
    F.testBit b = true ∧ F.log2 ≠ b := by
  by_cases eq : F.log2 = b
  · subst b
    simp [Nat.testBit_xor, Nat.testBit_log2 hn] at h
  · exact ⟨by simpa [Nat.testBit_xor, eq] using h, eq⟩

private theorem tail_disjoint {F W : Nat} (hn : F ≠ 0) (h : F &&& W = 0) :
    (F ^^^ bit F.log2) &&& W = 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases ht : (F ^^^ bit F.log2).testBit b with
  | false => rfl
  | true => exact outside_fixed h (tail_member hn ht).1

private theorem occupied {W X V i : Nat} (hv : Realizes W X V)
    (hw : W.testBit i = false) (hi : V.testBit i = true) :
    X.testBit i = true ∧ V = W ||| bit i := by
  rcases hv with ⟨_, rfl⟩ | ⟨x, hx, rfl⟩
  · simp [hw] at hi
  · have eq : x = i := by simpa [Nat.testBit_or, hw] using hi
    subst x
    exact ⟨hx, rfl⟩

theorem reserve_sound {S X W V : Nat} (h : reserve S X = true)
    (hv : Realizes W X V) (hs : S &&& W = 0) :
    ∃ b, S.testBit b = true ∧ V.testBit b = false := by
  simp only [reserve, Bool.and_eq_true, bne_iff_ne] at h
  have top := Nat.testBit_log2 h.1
  cases v : V.testBit S.log2 with
  | false => exact ⟨_, top, v⟩
  | true =>
    obtain ⟨hx, rfl⟩ := occupied hv (outside_fixed hs top) v
    have more : S ^^^ bit S.log2 ≠ 0 := by simpa [hx] using h.2
    obtain ⟨hb, ne⟩ := tail_member h.1 (Nat.testBit_log2 more)
    exact ⟨_, hb, by simp [Nat.testBit_or, outside_fixed hs hb, ne]⟩

theorem finish_sound {F X R W V w : Nat} (h : finish F X R = true)
    (hv : Realizes W X V) (hf : F &&& W = 0) (hw : R.testBit w = true) :
    ∃ b, F.testBit b = true ∧ (V ||| bit w).testBit b = false := by
  have nz : R ≠ 0 := by
    intro hr
    simp [hr] at hw
  simp only [finish, beq_iff_eq, nz, ite_false, Bool.and_eq_true, bne_iff_ne] at h
  have top := Nat.testBit_log2 h.1
  have rest := tail_disjoint h.1 hf
  by_cases eq : w = F.log2
  · subst w
    have hX : reserve (F ^^^ bit F.log2) X = true := by simpa [hw] using h.2.1
    obtain ⟨b, hb, freeb⟩ := reserve_sound hX hv rest
    obtain ⟨mem, ne⟩ := tail_member h.1 hb
    exact ⟨b, mem, by simp [Nat.testBit_or, freeb, ne]⟩
  cases v : V.testBit F.log2 with
  | false => exact ⟨_, top, by simp [Nat.testBit_or, v, eq]⟩
  | true =>
    obtain ⟨hx, rfl⟩ := occupied hv (outside_fixed hf top) v
    have hR : reserve (F ^^^ bit F.log2) R = true := by simpa [hx] using h.2.2
    have rwv : Realizes W R (W ||| bit w) := Or.inr ⟨w, hw, rfl⟩
    obtain ⟨b, hb, freeb⟩ := reserve_sound hR rwv rest
    obtain ⟨mem, ne⟩ := tail_member h.1 hb
    refine ⟨b, mem, ?_⟩
    simpa [Nat.testBit_or, ne] using freeb

end Renju
