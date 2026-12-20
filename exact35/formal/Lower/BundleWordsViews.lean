import Lower.BundleWordsState
import Lower.LastPair
import Lower.StraightForks
import Lower.StraightSweep

/-! Decode only buckets used at a particular rank. The following equalities
let the original safety, fork and endgame rules apply without extra premises. -/
namespace Renju.Lower.Words.Hist

@[inline] def three (s : Hist) : Seg.Hist := ⟨0,0,0,s.h,0⟩
@[inline] def twoThree (s : Hist) : Seg.Hist := ⟨0,0,s.t,s.h,0⟩
@[inline] def oneToThree (s : Hist) : Seg.Hist := ⟨0,s.o,s.t,s.h,0⟩

def safety (s : Hist) (B r : Nat) : Bundle :=
  if r == 0 then .empty else
  ⟨Seg.reserveWins s.three B, if r > 1 then s.t else 0,
    if r > 2 then s.o else 0, if r > 3 then s.z else 0⟩

theorem safety_eq (s : Hist) (B r : Nat) :
    s.safety B r = Seg.safety s.view B r := by
  rw [Seg.safety_eq]
  unfold safety Seg.limits
  split <;> rfl

def pairLimits (s : Hist) (B W r b : Nat) (tight : Bool) : Bundle :=
  if r == 0 then .empty else
  Seg.pairLimits ⟨if r > 2 then s.z else 0, if r > 1 then s.o else 0,s.t,0,0⟩ B W r b tight

theorem pairLimits_eq (s : Hist) (B W r b : Nat) (tight : Bool) :
    s.pairLimits B W r b tight = Seg.pairLimits s.view B W r b tight := by
  unfold pairLimits Seg.pairLimits
  by_cases z : r == 0
  · simp only [z,ite_true]
  by_cases a : r > 1 <;> by_cases d : r > 2 <;>
    simp only [z,a,d,ite_true,ite_false] <;> rfl

def spoilers (s t : Hist) (B W r : Nat) : Nat × Bundle :=
  let selected : Seg.Hist :=
    ⟨if r > 2 then s.z else 0,if r > 1 then s.o else 0,if r > 0 then s.t else 0,s.h,0⟩
  Seg.fastSpoilers selected t.three B W r

private theorem forks_eq (t : Hist) (F : Nat) :
    Seg.Spoilers.Repeated.fast t.three F = Seg.Spoilers.Repeated.fast t.view F := rfl

theorem spoilers_eq (s t : Hist) (B W r : Nat) :
    s.spoilers t B W r = Seg.fastSpoilers s.view t.view B W r := by
  simp only [spoilers,Seg.fastSpoilers,forks_eq]
  apply Prod.ext
  · rfl
  · by_cases z : r = 0
    · subst r; rfl
    have pos : r > 0 := by omega
    by_cases a : r > 1 <;> by_cases d : r > 2 <;>
      simp only [Seg.Spoilers.guard,Seg.limits,pos,a,d,ite_true,ite_false] <;> rfl

theorem immediate_eq (s : Hist) (B : Nat) :
    Seg.immediate s.top B = Seg.immediate s.view B := rfl

theorem wins_eq (s : Hist) (B W : Nat) :
    Seg.winsForWhite s.top B W = Seg.winsForWhite s.view B W := rfl

theorem clear_eq (s : Hist) (B W b : Nat) :
    Seg.pairClear s.three B W b = Seg.pairClear s.view B W b := rfl

theorem sweep_eq (s : Hist) (B W : Nat) :
    Straight.Sweep.check s.twoThree B W = Straight.Sweep.check s.view B W := rfl

theorem extra_eq (s : Hist) (B W : Nat) :
    Straight.quietExtra s.oneToThree B W = Straight.quietExtra s.view B W := rfl

end Renju.Lower.Words.Hist
