import Upper
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Audit utility. It is not imported by the theorem. It only inspects
elaborated declarations; the certificate computations happen when the
individual case modules are built. -/
open Lean Lean.Elab Command

namespace Review

def ordinary : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def additional (n : Name) : CommandElabM (List Name) := do
  return (← collectAxioms n).toList.filter fun a => !ordinary.contains a

def ensureOrdinary (n : Name) : CommandElabM Unit := do
  let deps ← additional n
  unless deps.isEmpty do throwError m!"Unexpected dependency for {n}: {deps}"

def propCheck (x : Expr) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) x (mkConst ``Bool.true)

/-- Construct List.all at an explicit predicate and with the certificate
belonging to the very same book as the locations. -/
def statement (m f : Name) : Expr :=
  let nat := mkConst ``Nat
  let pair := mkApp2 (mkConst ``Prod [0,0]) nat nat
  let fst := mkApp3 (mkConst ``Prod.fst [0,0]) nat nat (.bvar 0)
  let snd := mkApp3 (mkConst ``Prod.snd [0,0]) nat nat (.bvar 0)
  let body := mkApp3 (mkConst f) (mkConst (m ++ `cert)) fst snd
  let predicate := mkLambda `p .default pair body
  mkApp3 (mkConst ``List.all [0]) pair (mkConst (m ++ `entries)) predicate

def nativeType (x : Expr) : Expr :=
  let dec := mkApp2 (mkConst ``instDecidableEqBool) x (mkConst ``Bool.true)
  propCheck (mkApp2 (mkConst ``Decidable.decide) (propCheck x) dec)

def importedHere (m n : Name) : CommandElabM ConstantInfo := do
  let env ← getEnv
  let some k := env.getModuleIdxFor? n | throwError m!"not imported: {n}"
  unless env.header.moduleNames[k.toNat]! == m do throwError m!"wrong module for {n}"
  let val ← getConstInfo n
  if val.isUnsafe || !val.levelParams.isEmpty then throwError m!"unexpected declaration {n}"
  return val

def checkOne (key : String) : CommandElabM (Name × Nat) := do
  let m := Name.str `Cases key
  let n := m ++ `checked
  let .thmInfo t ← importedHere m n | throwError m!"missing theorem {n}"
  let .defnInfo c ← importedHere m (m ++ `cert) | throwError m!"missing embedded bytes {m}"
  let .defnInfo e ← importedHere m (m ++ `entries) | throwError m!"missing entries {m}"
  unless c.safety == .safe && e.safety == .safe do throwError m!"unsafe data {m}"
  let .app (.const ``Renju.decodeBook []) (.lit (.strVal s)) := c.value
    | throwError m!"missing inline string in {m}"
  let bytes ← IO.FS.readBinFile ("data/" ++ key ++ ".bin")
  unless bytes.size > 0 && Renju.decodeBook s == bytes do throwError m!"byte mismatch {m}"
  let expected := statement m `Renju.check
  unless t.type == propCheck expected do throwError m!"mismatched claim {n}: {t.type}"
  let [a] ← additional n | throwError m!"expected one computation for {n}"
  let .axiomInfo ax ← importedHere m a | throwError m!"expected native result: {a}"
  unless (n ++ `_native ++ `native_decide).isPrefixOf a do throwError m!"unexpected axiom {a}"
  let mode ← if ax.type == nativeType expected then pure "direct"
    else if ax.type == nativeType (statement m `Renju.quickCheck) then pure "cached"
    else throwError m!"unexpected native computation {a}: {ax.type}"
  logInfo m!"{key}: {bytes.size} bytes equal, {mode}, {a}"
  return (a, bytes.size)

def inspect (deps : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut axioms : Nat := 0
  let mut theorems : Nat := 0
  for (n,ci) in env.constants do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    if !([`Renju,`Upper,`Cases].any (·.isPrefixOf m)) then continue
    if let .axiomInfo _ := ci then
      unless deps.contains n do throwError m!"Unexpected axiom {n} from {m}"
      axioms := axioms + 1
    if ci.isTheorem then
      theorems := theorems + 1
      for a in ← additional n do
        unless deps.contains a && (m == `Upper || m.isPrefixOf a) do
          throwError m!"Unapproved axiom {a} in theorem {n} from {m}"
  unless theorems > 0 && axioms == deps.length do throwError "Unexpected project inventory"
  logInfo m!"Checked all {theorems} project theorems and {axioms} native declarations."

def keys := ["A15","B15","C15","D15","E15","F15","G15","H15","B14","C14","D14","E14","F14","G14","H14","C13","D13","E13","F13","G13","H13","D12","E12","F12","G12","H12","E11","F11","G11","H11","F10","G10","H10","G9","H9"]

def foundation : List Name := [
  `Renju.Geometry.wins_iff, `Renju.Geometry.whiteWin_iff, `Renju.FoulSpec.foul_iff,
  `Renju.FoulSpec.legal_iff, `Renju.Game.bw_iff, `Renju.safe_sound,
  `Renju.fastSafe_eq, `Renju.quickCheck_eq, `Renju.visit_sound,
  `Renju.check_sound,  `Renju.reduce35, `Renju.Game.permitted_exists, `Renju.Game.unique_length,
  `Renju.Game.from_empty, `Renju.Game.uniform, `Renju.fullBoard]

def basics (names : List Name) : CommandElabM Unit := do
  for n in names do
    let .thmInfo _ ← getConstInfo n | throwError m!"Missing theorem {n}"
    ensureOrdinary n
  logInfo m!"Only ordinary Lean dependencies on {names.length} core results."

def audit : CommandElabM Unit := do
  unless Lean.versionString == "4.36.0" do throwError "Expected Lean 4.36.0"
  basics foundation
  let results ← keys.mapM checkOne
  let deps := results.map Prod.fst
  let bytes := (results.map Prod.snd).sum
  unless deps.length == 35 && deps.eraseDups.length == 35 && bytes == 34133897 do
    throwError "Wrong number of books, bytes, or distinct native decisions"
  for name in [`upper35, `renju35, `strategy35] do
    let .thmInfo _ ← importedHere `Upper name | throwError m!"No theorem {name}"
    let extra ← additional name
    unless extra.length == 35 && deps.all (extra.contains ·) do
      throwError m!"Wrong set of computations in {name}"
  inspect deps
  logInfo m!"PASS. All three theorems use exactly {deps.length} book computations, {bytes} bytes checked."

end Review

set_option maxHeartbeats 0 in
run_cmd Review.audit

example : Renju.BW 35 .black 0 0 := upper35
example : Renju.Game.WinWithin 35 .black 0 0 := renju35

open Renju.Game in
example : ∃ σ : Policy, σ 0 0 = (7,7) ∧ ∀ τ : Reply, Permitted τ →
    ∃ t, t ≤ 35 ∧ t % 2 = 1 ∧ EndsInFive σ τ [] .black 0 0 t := strategy35

#print axioms upper35
#print axioms renju35
#print axioms strategy35
