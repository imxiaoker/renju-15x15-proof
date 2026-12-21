import Lower.SymmetryOpenings
import Lower.Inventory

/-! Relate the checked rows to the representative third moves. -/
namespace Renju.Lower
open Rows

def representativeKeys : List Key := allKeys.filter fun x => decide (7 ≤ x.1 % 15)

theorem representativeKeys_iff {b e : Nat} :
    (b,e) ∈ representativeKeys ↔
      Vacant B2 W2 b ∧ 7 ≤ b % 15 ∧ Vacant (B4 b) (W4 b) e := by
  simp only [representativeKeys,List.mem_filter,inKeys,decide_eq_true_eq]
  exact ⟨fun x => ⟨x.1.1,x.2,x.1.2⟩,fun x => ⟨⟨x.1,x.2.2⟩,x.2.1⟩⟩

def representativePending (checked : List Key) : List Key :=
  representativeKeys.filter fun x => !checked.contains x

theorem representativePending_iff {checked : List Key} {b e : Nat} :
    (b,e) ∈ representativePending checked ↔ Vacant B2 W2 b ∧
      7 ≤ b % 15 ∧ Vacant (B4 b) (W4 b) e ∧ (b,e) ∉ checked := by
  simp only [representativePending,List.mem_filter,representativeKeys_iff,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem,and_assoc]

def RepresentativeRemaining (checked : List Key) : Prop :=
  ∀ x ∈ representativePending checked, Holds 14 (B6 x.1 x.2) (W6 x.1 x.2)

theorem representativeRemaining_iff {checked : List Key} (valid : AllSolved checked) :
    RepresentativeRemaining checked ↔ RepresentativeAfterSix 14 := by
  constructor
  · intro h b v r e w
    by_cases done : (b,e) ∈ checked
    · exact (valid _ done).2.2
    exact h (b,e) (representativePending_iff.mpr ⟨v,r,w,done⟩)
  · rintro h ⟨b,e⟩ mem
    obtain ⟨v,r,w,_⟩ := representativePending_iff.mp mem
    exact h b v r e w

theorem lowerFromRepresentativeRemaining {checked : List Key} (valid : AllSolved checked)
    (h : RepresentativeRemaining checked) {d : Nat} (hd : d < 35) :
    ¬ Game.WinWithin d .black 0 0 :=
  lowerFromRepresentatives ((representativeRemaining_iff valid).mp h) hd

/-- Coverage depends on which opening pairs occur, so it can be checked separately from their
continuations. -/
theorem allRepresentatives {checked : List Key} (valid : AllSolved checked)
    (complete : representativePending checked = []) : RepresentativeAfterSix 14 := by
  apply (representativeRemaining_iff valid).mp
  intro x mem
  rw [complete] at mem
  contradiction

end Renju.Lower
