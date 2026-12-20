import Lower.BundleWordsFinalState
import Lower.BundleWordsViews
import Lower.StraightMasksEnd

/-! Avoid decoding any bucket unused by the particular certificate rule. -/
namespace Renju.Lower.WordsFinal
open Seg.Filters

def safety (s : Words.Hist) (m : Active) (r : Nat) : Bundle :=
  if r == 0 then .empty else
  ⟨project m s.h,if r > 1 then s.t else 0,if r > 2 then s.o else 0,if r > 3 then s.z else 0⟩

theorem safety_eq (s : Words.Hist) (m : Active) (r : Nat) :
    safety s m r = Seg.Filters.safety s.view m r := rfl

def pairLimits (s : Words.Hist) (m : Active) (r b : Nat) (tight : Bool) : Bundle :=
  if r == 0 then .empty else
  Seg.Filters.pairLimits ⟨if r > 2 then s.z else 0,if r > 1 then s.o else 0,s.t,0,0⟩ m r b tight

theorem pairLimits_eq (s : Words.Hist) (m : Active) (r b : Nat) (tight : Bool) :
    pairLimits s m r b tight = Seg.Filters.pairLimits s.view m r b tight := by
  unfold pairLimits Seg.Filters.pairLimits
  by_cases z : r == 0
  · simp only [z,ite_true]
  by_cases a : r > 1 <;> by_cases d : r > 2 <;>
    simp only [z,a,d,ite_true,ite_false] <;> rfl

def spoilers (s t : Words.Hist) (B W r : Nat) (m : Active) : Nat × Bundle :=
  let selected : Seg.Hist :=
    ⟨if r > 2 then s.z else 0,if r > 1 then s.o else 0,if r > 0 then s.t else 0,s.h,0⟩
  Seg.Filters.spoilers selected t.three B W r m

private theorem forks_eq (t : Words.Hist) (F : Nat) :
    Seg.Spoilers.Repeated.fast t.three F = Seg.Spoilers.Repeated.fast t.view F := rfl

private theorem guard_small (r o z t : Nat) (f : Nat → Nat) :
    (if r == 0 then Bundle.empty else
      Seg.limits r (f (if r > 0 then t else 0))
        (if r > 1 then o else 0) (if r > 2 then z else 0) 0) =
    (if r == 0 then Bundle.empty else Seg.limits r (f t) o z 0) := by
  by_cases zero : r = 0
  · subst r; rfl
  have pos : r > 0 := by omega
  by_cases a : r > 1 <;> by_cases d : r > 2 <;>
    simp only [Seg.limits,pos,a,d,ite_true,ite_false]

private theorem guard_eq (s : Seg.Hist) (r links : Nat) (m : Active) :
    Seg.Filters.guard ⟨if r > 2 then s.z else 0,if r > 1 then s.o else 0,
      if r > 0 then s.t else 0,s.h,0⟩ m r links = Seg.Filters.guard s m r links :=
  guard_small r s.o s.z s.t (fun u => project m s.h ||| project m u ||| links)

theorem spoilers_eq (s t : Words.Hist) (B W r : Nat) (m : Active) :
    spoilers s t B W r m = Seg.Filters.spoilers s.view t.view B W r m := by
  simp only [spoilers,Seg.Filters.spoilers,forks_eq]
  exact congrArg (Prod.mk _) (guard_eq s.view r _ m)

theorem immediate_eq (s : Words.Hist) (m : Active) :
    Seg.Filters.immediate s.top m = Seg.Filters.immediate s.view m := rfl

theorem clear_eq (s : Words.Hist) (m : Active) (b : Nat) :
    Seg.Filters.pairClear s.three m b = Seg.Filters.pairClear s.view m b := rfl

theorem sweep_eq (s : Words.Hist) (m : Active) (B W : Nat) :
    Seg.Filters.check s.twoThree B W m = Seg.Filters.check s.view B W m := rfl

end Renju.Lower.WordsFinal
