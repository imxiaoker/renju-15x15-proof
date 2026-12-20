import Lower.ThirdTurn
namespace Renju.Lower

/-- Use a winning point for White to reduce Black's freedom to a single reply.
Both the threat and the exceptional reply are verified. -/
def withThreat (answer : Nat → Bool) (B W : Nat) : Bool :=
  let T := wins W &&& free B W
  T != 0 && clear B W && answer T.log2

theorem withThreat_sound {answer : Nat → Bool} {k B W : Nat}
    (resp : ∀ b, answer b = true → Answer k B W b)
    (h : withThreat answer B W = true) : Holds (k+1) B W := by
  simp only [withThreat,Bool.and_eq_true,bne_iff_ne] at h
  have cell := Nat.testBit_log2 h.1.1
  rw [Nat.testBit_and,Bool.and_eq_true] at cell
  exact uniqueWhite h.1.2 (free_iff.mp cell.2) (exactImpliesFive cell.1) (resp _ h.2)

def lastDefense (B W b : Nat) : Bool :=
  let S := B ||| bit b
  blockOne S W || (wins W &&& free S W) != 0 || foul S W b

theorem lastDefense_sound {B W b : Nat}
    (h : lastDefense B W b = true) : Answer 1 B W b := by
  intro legal
  simp only [lastDefense,legal,Bool.or_false,Bool.or_eq_true,bne_iff_ne] at h
  rcases h with one|win
  · obtain ⟨w,v,g⟩ := blockOne_sound one
    exact ⟨w,v,Or.inr g⟩
  have cell := Nat.testBit_log2 win
  rw [Nat.testBit_and,Bool.and_eq_true] at cell
  exact ⟨_,free_iff.mp cell.2,Or.inl (exactImpliesFive cell.1)⟩

def twoPlus (B W : Nat) : Bool :=
  withThreat (lastDefense B W) B W || pairMask B W

theorem twoPlus_sound {B W : Nat} (h : twoPlus B W = true) : Holds 2 B W := by
  rw [twoPlus,Bool.or_eq_true] at h
  exact h.elim (withThreat_sound fun _ ok => lastDefense_sound ok) pairMask_sound

def options (step : Nat → Nat → Bool) (B W : Nat) : Bool :=
  let F := free B W
  let T := wins B &&& F
  let play := fun w => whiteWin W w || step B (W ||| bit w)
  if T != 0 then tryReplies B W play 1 T
  else
    let force := suspects W B &&& F
    let block := without (suspects B W &&& F) force
    tryReplies B W play 225 force || tryReplies B W play 225 block ||
      tryReplies B W play 225 (without F (force ||| block))

theorem options_sound {step : Nat → Nat → Bool} {B W k : Nat}
    (ih : ∀ {S T}, step S T = true → Holds k S T)
    (h : options step B W = true) :
    ∃ w, Vacant B W w ∧ (whiteWin W w = true ∨ Holds k B (W ||| bit w)) := by
  have aux {n R : Nat}
      (h : tryReplies B W (fun w => whiteWin W w || step B (W ||| bit w)) n R = true) :
      ∃ w, Vacant B W w ∧ (whiteWin W w = true ∨ Holds k B (W ||| bit w)) := by
    obtain ⟨w,v,ok⟩ := tryReplies_sound h
    rw [Bool.or_eq_true] at ok
    exact ⟨w,v,ok.imp_right ih⟩
  simp only [options] at h
  split at h
  · exact aux h
  simp only [Bool.or_eq_true] at h
  exact h.elim (fun a => a.elim aux aux) aux

def answerAt (step : Nat → Nat → Bool) (B W b : Nat) : Bool :=
  options step (B ||| bit b) W || foul (B ||| bit b) W b

theorem answerAt_sound {step : Nat → Nat → Bool} {B W b k : Nat}
    (ih : ∀ {S T}, step S T = true → Holds k S T)
    (h : answerAt step B W b = true) : Answer k B W b := by
  intro legal
  simp only [answerAt,legal,Bool.or_false] at h
  exact options_sound ih h

def threePlus (B W : Nat) : Bool :=
  withThreat (answerAt twoPlus B W) B W || thirdTurn B W

theorem threePlus_sound {B W : Nat} (h : threePlus B W = true) : Holds 3 B W := by
  rw [threePlus,Bool.or_eq_true] at h
  exact h.elim (withThreat_sound fun _ ok => answerAt_sound twoPlus_sound ok) thirdTurn_sound

def forkDefense (f g : Fork) (step : Nat → Nat → Bool) (B W : Nat) : Bool :=
  let cover := f.acceptedRegion B W ||| g.acceptedRegion B W
  clear B W && every (without (free B W) cover) (answerAt step B W)

theorem forkDefense_sound {f g : Fork} {step : Nat → Nat → Bool} {B W k : Nat}
    (ih : ∀ {S T}, step S T = true → Holds (k+1) S T)
    (h : forkDefense f g step B W = true) : Holds (k+2) B W := by
  simp only [forkDefense,Bool.and_eq_true] at h
  rw [Holds]
  intro b v
  refine ⟨noWin h.1 b v,fun leg => Or.inr ?_⟩
  cases a : (f.acceptedRegion B W).testBit b with
  | true => exact Fork.covers v a leg
  | false =>
    cases c : (g.acceptedRegion B W).testBit b with
    | true => exact Fork.covers v c leg
    | false =>
      have mem : (without (free B W)
          (f.acceptedRegion B W ||| g.acceptedRegion B W)).testBit b = true := by
        simp [Nat.testBit_or,a,c,free_iff.mpr v]
      have r := every_sound (x := b) h.2 mem
      exact answerAt_sound ih r leg

end Renju.Lower
