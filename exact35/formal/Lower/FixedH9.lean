import Lower.Strategies

/-! A single legal White defense beginning at H9. The witness can depend on
all previous moves. Once the opening is fixed, the existing minimax reply
works at every later decision with the same 34-ply horizon. -/
namespace Renju.Lower
open Game

private noncomputable def h9Reply : Reply := fun hist B W =>
  if hist.length = 1 ∧ B = bit 112 ∧ W = 0 then (6,7)
  else testReply 34 hist B W

private theorem h9Permitted : Permitted h9Reply := by
  intro hist B W legal
  unfold h9Reply
  split
  · rename_i h
    rw [h.2.1,h.2.2]
    exact (free_point _ _ _).mp (by unfold Vacant; decide)
  exact permitted_test 34 hist B W legal

private theorem afterH9 {σ : Policy} {h : List Point} {s : Side} {B W t : Nat}
    (g : EndsInFive σ h9Reply h s B W t) (long : 2 ≤ h.length) :
    EndsInFive σ (testReply 34) h s B W t := by
  induction g with
  | five e f w => exact .five e f w
  | black e f n l _ ih => exact .black e f n l (ih (by simp; omega))
  | @white h B W t e n _ ih =>
    have neq : h.length ≠ 1 := by omega
    have rest := ih (by simp; omega)
    have eq : h9Reply h B W = testReply 34 h B W := by simp [h9Reply,neq]
    rw [eq] at e n rest
    exact .white e n rest

/-- H8 has coordinates `(7,7)` and H9 has coordinates `(6,7)` because
rows are counted from the top. The game length includes both stones. -/
theorem singleH9 (guard : Holds 16 (bit 112) (bit 97)) :
    ∃ τ : Reply, Permitted τ ∧ τ [(7,7)] (bit 112) 0 = (6,7) ∧
      ∀ σ : Policy, ∀ t, t ≤ 34 → ¬ EndsInFive σ τ [] .black 0 0 t := by
  refine ⟨h9Reply,h9Permitted,rfl,?_⟩
  intro σ t ht g
  cases g with
  | five e first line =>
    rw [first rfl] at line
    have no : (wins 0).testBit 112 = false := by decide +kernel
    have yes : (wins 0).testBit 112 = true :=
      (Geometry.wins_iff 0 112).mpr ⟨by decide,line⟩
    exact Bool.false_ne_true (no.symm.trans yes)
  | black e first n l rest =>
    rw [first rfl,Nat.zero_or] at rest
    cases rest with
    | white _ _ play =>
      have win := replayImpliesWin (afterH9 play (by decide))
        (by simp only [List.length_cons,List.length_nil]; omega)
      have wins : WinWithin 32 .black (bit 112) (bit 97) := by
        rw [Nat.zero_or] at win
        exact win
      exact reject guard (d := 32) (by decide) ((bw_iff 32 .black _ _ (by decide)).mpr wins)

/-- A Black strategy wins by ply 35 against every legal White reply.
A single White defense with second move H9 prevents every Black strategy
from winning by ply 34. Against each other they finish on ply 35. -/
theorem sharpStrategies (upper : WinWithin 35 .black 0 0)
    (guard : Holds 16 (bit 112) (bit 97)) :
    ∃ σ : Policy, ∃ τ : Reply,
      σ 0 0 = (7,7) ∧ Permitted τ ∧ τ [(7,7)] (bit 112) 0 = (6,7) ∧
      (∀ τ' : Reply, Permitted τ' →
        ∃ t, t ≤ 35 ∧ t % 2 = 1 ∧ EndsInFive σ τ' [] .black 0 0 t) ∧
      (∀ σ' : Policy, ∀ t, t ≤ 34 → ¬ EndsInFive σ' τ [] .black 0 0 t) ∧
      EndsInFive σ τ [] .black 0 0 35 := by
  obtain ⟨σ,first,win⟩ := from_empty upper
  obtain ⟨τ,legal,second,defend⟩ := singleH9 guard
  obtain ⟨t,le,_,play⟩ := win τ legal
  have gt : ¬ t ≤ 34 := fun h => defend σ t h play
  have eq : t = 35 := by omega
  exact ⟨σ,τ,first,legal,second,win,defend,eq ▸ play⟩

end Renju.Lower
