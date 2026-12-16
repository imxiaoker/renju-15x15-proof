import Upper
open Renju.Game

example : WinWithin 35 .black 0 0 := renju35

example :
    ∃ σ : Policy, σ 0 0 = (7,7) ∧ ∀ τ : Reply, Permitted τ →
      ∃ t, t ≤ 35 ∧ t % 2 = 1 ∧ EndsInFive σ τ [] .black 0 0 t :=
  strategy35

#check upper35
#check renju35
#check strategy35
#print axioms Renju.fullBoard
#print axioms Renju.Game.from_empty
#print axioms Renju.Game.bw_iff
#print axioms Renju.FoulSpec.foul_iff
#print axioms Renju.check_sound
#print axioms Renju.quickCheck_eq
