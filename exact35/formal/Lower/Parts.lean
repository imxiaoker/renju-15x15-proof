import Lower.Leaves
import Lower.SymmetryCoverage

/-! Segmented certificates are collections of implications. Every premise
must be present as another checked conclusion at a smaller Black horizon.
The last test concerns the actual six-ply boards from the opening table. -/
namespace Renju.Lower.Parts
open Leaves

structure Job where
  goal : Goal
  deps : List Goal
  first : Nat
  stop : Nat

def run (data : ByteArray) (j : Job) := Leaves.check data j.deps j.goal j.first j.stop

def Checked (items : List Job) : Prop := ∀ j ∈ items, Proved j.deps → Defended j.goal

theorem byData {data : ByteArray} {items : List Job} (checked : items.all (run data) = true) :
    Checked items :=
  fun j hj => Leaves.check_sound (List.all_eq_true.mp checked j hj)

theorem join {a b : List Job} (x : Checked a) (y : Checked b) : Checked (a ++ b) := by
  intro j hj
  exact (List.mem_append.mp hj).elim (x _) (y _)

def signature (x : Goal) : Goal := (x.1,D4.canonical x.2.1 x.2.2)

theorem signed (x : Goal) : Defended x ↔ Defended (signature x) :=
  D4.canonical_iff x.1 x.2.1 x.2.2

def index (items : List Job) : Std.HashSet Goal :=
  Std.HashSet.ofList (items.map (fun j => signature j.goal))

theorem member {items : List Job} {q : Goal} :
    (index items).contains (signature q) = true ↔ ∃ j ∈ items, signature j.goal = signature q := by
  rw [Std.HashSet.contains_iff_mem,index,Std.HashSet.mem_ofList,List.contains_iff_mem,List.mem_map]

def closed (items : List Job) : Bool :=
  let known := index items
  items.all fun j => j.deps.all fun q => q.1 < j.goal.1 && known.contains (signature q)

theorem discharge {items : List Job} (h : Checked items) (ok : closed items = true) :
    ∀ n : Nat, ∀ q : Goal, q.1 < n → (index items).contains (signature q) = true → Defended q := by
  unfold closed at ok
  dsimp only at ok
  intro n
  induction n with
  | zero => intro q lt; omega
  | succ n ih =>
    intro q lt found
    obtain ⟨j,m,e⟩ := member.mp found
    have ke := congrArg Prod.fst e
    change j.goal.1 = q.1 at ke
    apply (signed q).mpr
    rw [← e]
    apply (signed _).mp
    apply h j m
    intro child hc
    have step := List.all_eq_true.mp (List.all_eq_true.mp ok j m) child hc
    simp only [Bool.and_eq_true,decide_eq_true_eq] at step
    exact ih child (by omega) step.2

theorem finish {items : List Job} (h : Checked items) (ok : closed items = true) :
    Proved (items.map Job.goal) := by
  intro q hq
  apply discharge h ok (q.1+1) _ (by omega)
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact member.mpr ⟨j,hj,rfl⟩

def covers (items : List Job) (keys : List Rows.Key) : Bool :=
  let known := index items
  keys.all fun x => known.contains (signature (target x.1 x.2))

theorem rows {items : List Job} {keys : List Rows.Key}
    (h : Checked items) (ok : closed items = true) (hit : covers items keys = true) :
    D4.Verified 14 keys := by
  intro x hx
  exact at_six (discharge h ok 15 _ (by decide : 14 < 15) (List.all_eq_true.mp hit x hx))

end Renju.Lower.Parts
