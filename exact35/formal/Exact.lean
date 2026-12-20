import Upper
import Lower.FixedH9
import Proofs.Solutions
import Lean.Util.CollectAxioms

namespace Renju.Lower
open Game
set_option maxHeartbeats 0

theorem lower35 {d : Nat} (lt : d < 35) : ¬ WinWithin d .black 0 0 :=
  fromH9 Solutions.defended lt

theorem through34 :
    ∃ τ : Reply, Permitted τ ∧ τ [(7,7)] (bit 112) 0 = (6,7) ∧
      ∀ σ : Policy, ∀ t, t ≤ 34 → ¬ EndsInFive σ τ [] .black 0 0 t :=
  singleH9 Solutions.defended

theorem value35 (d : Nat) : WinWithin d .black 0 0 ↔ 35 ≤ d :=
  optimal renju35 Solutions.defended d

theorem sharp35 (d : Nat) : Guaranteed d ↔ 35 ≤ d :=
  (guarantee_iff d).trans (value35 d)

theorem optimalPair :
    ∃ σ : Policy, ∃ τ : Reply,
      σ 0 0 = (7,7) ∧ Permitted τ ∧ τ [(7,7)] (bit 112) 0 = (6,7) ∧
      (∀ τ' : Reply, Permitted τ' →
        ∃ t, t ≤ 35 ∧ t % 2 = 1 ∧ EndsInFive σ τ' [] .black 0 0 t) ∧
      (∀ σ' : Policy, ∀ t, t ≤ 34 → ¬ EndsInFive σ' τ [] .black 0 0 t) ∧
      EndsInFive σ τ [] .black 0 0 35 :=
  sharpStrategies renju35 Solutions.defended

run_cmd do
  let nativeOnly := fun (xs : Array Lean.Name) =>
    xs.filter fun a => !(a == ``propext || a == ``Classical.choice || a == ``Quot.sound)
  let upper := nativeOnly (← Lean.collectAxioms ``renju35)
  let lower := nativeOnly (← Lean.collectAxioms ``lower35)
  let u := Std.HashSet.ofList upper.toList
  let l := Std.HashSet.ofList lower.toList
  unless upper.size == 35 && lower.all (fun n => !u.contains n) do
    throwError "Unexpected overlap or count in native proof dependencies"
  for theoremName in [``renju35, ``lower35, ``through34, ``value35, ``sharp35, ``optimalPair] do
    let used := nativeOnly (← Lean.collectAxioms theoremName)
    let needsLower := theoremName != ``renju35
    let needsUpper := theoremName != ``lower35 && theoremName != ``through34
    let expected := (if needsUpper then upper.size else 0) + (if needsLower then lower.size else 0)
    for a in used do
      unless a.toString.contains "._native.native_decide.ax_" &&
          ((needsUpper && u.contains a) || (needsLower && l.contains a)) do
        throwError "Unexpected axiom {a} in {theoremName}"
    unless used.size == expected do
      throwError "Unexpected number of dependencies for {theoremName}"
    Lean.logInfo m!"{theoremName} uses {used.size} native computations"

#print axioms sharp35

end Renju.Lower
