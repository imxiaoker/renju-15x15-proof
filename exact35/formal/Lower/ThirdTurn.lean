import Lower.Three
namespace Renju.Lower

/-- Failing to find a response is inconclusive. A successful search always
produces a vacant response whose child passed the supplied test. -/
def tryReplies (B W : Nat) (test : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, choices =>
    if choices == 0 then false else
      let w := choices.log2
      ((free B W).testBit w && test w) || tryReplies B W test n (choices ^^^ bit w)

theorem tryReplies_sound {B W : Nat} {test : Nat → Bool} {n choices : Nat}
    (h : tryReplies B W test n choices = true) :
    ∃ w, Vacant B W w ∧ test w = true := by
  induction n generalizing choices with
  | zero => simp [tryReplies] at h
  | succ n ih =>
    rw [tryReplies] at h
    split at h
    · contradiction
    simp only [Bool.and_eq_true,Bool.or_eq_true] at h
    rcases h with ⟨v,t⟩ | tail
    · exact ⟨_,free_iff.mp v,t⟩
    · exact ih tail

def answerTwo (B W : Nat) : Bool :=
  let F := free B W
  let must := wins B &&& F
  let play := fun w => pairMask B (W ||| bit w)
  if must != 0 then tryReplies B W play 1 must
  else
    let candidates := suspects B W &&& F
    if candidates == 0 then tryReplies B W play 1 F
    else tryReplies B W play 225 candidates || tryReplies B W play 225 (without F candidates)

theorem answerTwo_sound {B W : Nat} (h : answerTwo B W = true) :
    ∃ w, Vacant B W w ∧ Holds 2 B (W ||| bit w) := by
  have step {k m : Nat}
      (ok : tryReplies B W (fun w => pairMask B (W ||| bit w)) k m = true) :
      ∃ w, Vacant B W w ∧ Holds 2 B (W ||| bit w) := by
    obtain ⟨w,v,child⟩ := tryReplies_sound ok
    exact ⟨w,v,pairMask_sound child⟩
  simp only [answerTwo] at h
  split at h
  · exact step h
  split at h
  · exact step h
  · rw [Bool.or_eq_true] at h
    exact h.elim step step

def thirdTurn (B W : Nat) : Bool :=
  let F := free B W
  let R := Three.group B W F.log2
  clear B W && every (without F R) fun b =>
    answerTwo (B ||| bit b) W || foul (B ||| bit b) W b

theorem thirdTurn_sound {B W : Nat} (h : thirdTurn B W = true) : Holds 3 B W := by
  simp only [thirdTurn,Bool.and_eq_true] at h
  rw [Holds]
  intro b v
  refine ⟨noWin h.1 b v, fun legal => Or.inr ?_⟩
  cases hb : (Three.group B W (free B W).log2).testBit b with
  | true => exact Three.group_sound hb legal
  | false =>
    have mem : (without (free B W) (Three.group B W (free B W).log2)).testBit b = true := by
      simp [free_iff.mpr v,hb]
    have ok := every_sound (x := b) h.2 mem
    simp only [legal,Bool.or_false] at ok
    obtain ⟨w,vw,d⟩ := answerTwo_sound ok
    exact ⟨w,vw,Or.inr d⟩

end Renju.Lower
