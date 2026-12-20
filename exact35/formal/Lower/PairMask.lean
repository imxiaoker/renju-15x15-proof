import Lower.Endgame

namespace Renju.Lower

/-- Overapproximate possible attacks. The soundness proof checks the complement
with quiet, so even wraparound or a faulty hint cannot certify a false result. -/
@[inline] def candidates (d B W : Nat) : Nat :=
  let b := B >>> d
  let c := B >>> (2*d)
  let e := B >>> (3*d)
  let f := B >>> (4*d)
  let l := B &&& b
  let r := e &&& f
  let triples := (l &&& (e ||| f)) ||| ((B ||| b) &&& r) |||
    (c &&& (l ||| r ||| ((B ||| b) &&& (e ||| f))))
  if triples == 0 then 0 else
  let occupied := W ||| (W >>> d) ||| (W >>> (2*d)) ||| (W >>> (3*d)) ||| (W >>> (4*d))
  let s := without triples occupied
  s ||| (s <<< d) ||| (s <<< (2*d)) ||| (s <<< (3*d)) ||| (s <<< (4*d))

def suspects (B W : Nat) : Nat :=
  candidates 1 B W ||| candidates 15 B W ||| candidates 14 B W ||| candidates 16 B W

def singleCheck (B W b : Nat) : Bool :=
  blockOne (B ||| bit b) W || foul (B ||| bit b) W b

def pairMask (B W : Nat) : Bool :=
  let S := free B W
  let A := suspects B W
  if W &&& B == 0 && twoEmpty S && quiet W B (without S A) then
    clear B W && every (S &&& A) (singleCheck B W)
  else pair B W

theorem pairMask_sound {B W : Nat} (h : pairMask B W = true) : Holds 2 B W := by
  unfold pairMask at h
  dsimp only at h
  split at h
  · rename_i ic
    simp only [Bool.and_eq_true,beq_iff_eq] at ic
    rw [Bool.and_eq_true] at h
    rw [Holds]
    intro b v
    refine ⟨noWin h.1 b v,fun legal => Or.inr ?_⟩
    cases risk : (suspects B W).testBit b with
    | true =>
      have mem : (free B W &&& suspects B W).testBit b = true := by
        simp [Nat.testBit_and,free_iff.mpr v,risk]
      have hr := every_sound h.2 mem
      simp only [singleCheck,legal,Bool.or_false] at hr
      obtain ⟨w,vw,n⟩ := blockOne_sound hr
      exact ⟨w,vw,Or.inr n⟩
    | false =>
      obtain ⟨w,vw⟩ := otherEmpty ic.1.2 b
      refine ⟨w,vw,Or.inr ?_⟩
      rw [Holds]
      intro p vp
      refine ⟨?_,fun _ => Or.inl rfl⟩
      have ew := vp.2.2
      rw [Nat.testBit_or,Bool.or_eq_false_iff] at ew
      have inX : (without (free B W) (suspects B W)).testBit b = true := by
        simp [free_iff.mpr v,risk]
      have sep : W &&& (B ||| bit b) = 0 := white_add ic.1.1 v.2.2
      have no := quiet_sound ic.2 (Or.inr ⟨b,inX,rfl⟩) ew.1 sep
      exact Bool.eq_false_iff.mpr (fun e => Bool.false_ne_true (no.symm.trans (exactImpliesFive e)))
  · exact pair_sound h

end Renju.Lower
