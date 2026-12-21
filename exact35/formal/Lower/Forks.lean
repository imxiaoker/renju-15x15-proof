import Lower.Branch
import Lower.PairMask

namespace Renju.Lower

/-- A White reply and the two winning points it leaves. -/
structure Fork where
  w : Nat
  u : Nat
  v : Nat

namespace Fork

def region (f : Fork) (B W : Nat) : Nat :=
  without (free B W)
    (bit f.w ||| bit f.u ||| bit f.v ||| suspects B (W ||| bit f.w))

def valid (f : Fork) (B W R : Nat) : Bool :=
  let S := W ||| bit f.w
  let F := free B S
  (free B W).testBit f.w && (S &&& B == 0) &&
  f.u != f.v && F.testBit f.u && F.testBit f.v &&
  whiteWin S f.u && whiteWin S f.v &&
  !(R.testBit f.w || R.testBit f.u || R.testBit f.v) &&
  quiet S B R

theorem putOther {B W p b : Nat} (v : Vacant B W p) (ne : b ≠ p) :
    Vacant (B ||| bit b) W p :=
  ⟨v.1,by simp [Nat.testBit_or,v.2.1,ne],v.2.2⟩

theorem clearAfter {B S R b : Nat} (q : quiet S B R = true)
    (d : S &&& B = 0) (inR : R.testBit b = true) (vb : S.testBit b = false) :
    clear (B ||| bit b) S = true := by
  have sep : S &&& (B ||| bit b) = 0 := white_add d vb
  unfold clear
  rw [beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  cases m : (free (B ||| bit b) S).testBit i with
  | false => simp
  | true =>
    have nw := quiet_sound q (Or.inr ⟨b,inR,rfl⟩) (free_iff.mp m).2.2 sep
    cases e : (wins (B ||| bit b)).testBit i with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true (nw.symm.trans (exactImpliesFive e)))

theorem valid_sound {f : Fork} {B W R b k : Nat} (h : f.valid B W R = true)
    (v : Vacant B W b) (inR : R.testBit b = true) :
    Answer (k+1) B W b := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Bool.not_eq_true',
    Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨vw,d⟩,ne⟩,vu⟩,vz⟩,wu⟩,wz⟩,⟨⟨aw,au⟩,az⟩⟩,q⟩ := h
  have diff {p : Nat} (z : R.testBit p = false) : b ≠ p := by
    intro e
    subst p
    exact Bool.false_ne_true (z.symm.trans inR)
  have dw := diff aw
  have blank : (W ||| bit f.w).testBit b = false := by
    simp [Nat.testBit_or,v.2.2,Ne.symm dw]
  exact fun _ => ⟨f.w,putOther (free_iff.mp vw) dw,
    Or.inr (twoWhite (clearAfter q d inR blank)
      (putOther (free_iff.mp vu) (diff au)) wu
      (putOther (free_iff.mp vz) (diff az)) wz ne)⟩

def acceptedRegion (f : Fork) (B W : Nat) : Nat :=
  let R := f.region B W
  if f.valid B W R then R else 0

theorem covers {f : Fork} {B W b k : Nat} (v : Vacant B W b)
    (h : (f.acceptedRegion B W).testBit b = true) : Answer (k+1) B W b := by
  simp only [acceptedRegion] at h
  split at h
  · rename_i ok
    exact valid_sound ok v h
  · simp at h

end Fork
end Renju.Lower
