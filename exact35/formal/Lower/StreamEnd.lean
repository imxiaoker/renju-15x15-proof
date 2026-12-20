import Lower.Stream
import Lower.StraightSweep
import Lower.Spoilers

namespace Renju.Lower.Stream
open Seg

def forced (data : ByteArray) (step : Step) (a : Position) (k r c u : Nat)
    (g : Bundle) : Output :=
  if k == 1 && byte data c == 251 then
    if pairClear a.p a.B a.W u then
      some (c+1,(g.meet (pairLimits a.p a.B a.W r u false)).reservePoint u)
    else none
  else
    match single data step a r u c with
    | some (d,h) => some (d,(g.meet h).reservePoint u)
    | none => none

theorem forced_ok {data : ByteArray} {step : Step} {a : Position} {k r u c d : Nat}
    {g t : Bundle} (ih : Sound step k) (p : a.Good (k+1) r)
    (safe : NoFive a.B a.W r g.toGuard)
    (hit : (winsForWhite a.q a.B a.W).testBit u = true)
    (result : forced data step a k r c u g = some (d,t)) :
    Covers (k+1) a.B a.W r t.toGuard := by
  unfold forced at result
  split at result
  · rename_i test
    rw [Bool.and_eq_true,beq_iff_eq] at test
    have eq : k = 1 := test.1
    subst k
    split at result
    · rename_i check
      cases result
      exact Seg.forced_sound p.black p.white p.width safe hit check
    · contradiction
  · split at result
    · rename_i d' e h
      cases result
      exact oneExit p.white hit safe (single_ok ih p (white_hit p.white hit).1 h)
    · contradiction

def ordinary (data : ByteArray) (step : Step) (a : Position) (k r c : Nat)
    (g : Bundle) : Output :=
  let tag := byte data c
  if k == 1 && pairClear a.p a.B a.W 225 then
    let tight := r != 0 && tag == 249
    some ((if tight then c+1 else c),g.meet (pairLimits a.p a.B a.W r 225 tight))
  else if k == 2 && r == 0 && tag == 253 then
    if Straight.Sweep.check a.p a.B a.W then some (c+1,g) else none
  else if k == 2 && r == 1 && tag == 248 then
    match Straight.quietExtra a.p a.B a.W with
    | some blocked => some (c+1,g.meet ⟨blocked,0,0,0⟩)
    | none => none
  else if tag == 252 && k >= 2 && k <= 4 then
    let (m,h) := spoilers a.p a.q a.B a.W r
    visit data step a r (c+1) m g h
  else if tag == 255 then
    visit data step a r (c+1) (free a.B a.W) g .empty
  else common data step a r c g

set_option maxHeartbeats 700000 in
theorem ordinary_ok {data : ByteArray} {step : Step} {a : Position} {k r c d : Nat}
    {g t : Bundle} (ih : Sound step k) (p : a.Good (k+1) r)
    (base : immediate a.p a.B = true) (safe : NoFive a.B a.W r g.toGuard)
    (result : ordinary data step a k r c g = some (d,t)) :
    Covers (k+1) a.B a.W r t.toGuard := by
  unfold ordinary at result
  dsimp only at result
  split at result
  · rename_i z
    rw [Bool.and_eq_true,beq_iff_eq] at z
    obtain ⟨rfl,ok⟩ := z
    cases result
    exact Seg.pair_sound p.black p.width safe ok
  split at result
  · rename_i z
    simp only [Bool.and_eq_true,beq_iff_eq] at z
    obtain ⟨⟨rfl,rfl⟩,_⟩ := z
    split at result
    · rename_i ok
      cases result
      exact Straight.Sweep.covers p.black p.width safe ok
    · contradiction
  split at result
  · rename_i z
    simp only [Bool.and_eq_true,beq_iff_eq] at z
    obtain ⟨⟨rfl,rfl⟩,_⟩ := z
    split at result
    · rename_i blocked ok
      cases result
      exact Straight.covers248 p.black p.width safe ok
    · contradiction
  split at result
  · rename_i z
    simp only [Bool.and_eq_true,decide_eq_true_eq] at z
    have ge : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) z.1.2
    exact visit_ok ih p safe (spoilers_sound p.black p.white p.width ge base) result
  split at result
  · apply visit_ok ih p safe _ result
    intro b v bad
    exact False.elim (Bool.false_ne_true (bad.symm.trans (free_iff.mpr v)))
  · exact common_ok ih p safe result

def node (data : ByteArray) (step : Step) (a : Position) (k r c : Nat) : Output :=
  if immediate a.p a.B then
    let g := safety a.p a.B r
    if k == 0 then some (c,g) else
    let targets := winsForWhite a.q a.B a.W
    if targets == 0 then ordinary data step a k r c g
    else if twoEmpty targets then some (c,reserveAll g targets)
    else forced data step a k r c targets.log2 g
  else none

theorem node_ok {data : ByteArray} {step : Step} {a : Position} {k r c d : Nat} {t : Bundle}
    (ih : Sound step k) (p : a.Good (k+1) r)
    (result : node data step a k r c = some (d,t)) :
    Covers (k+1) a.B a.W r t.toGuard := by
  unfold node at result
  dsimp only at result
  split at result
  · rename_i base
    have safe := safety_sound (r := r) p.black p.width.sep base
    split at result
    · rename_i z
      rw [beq_iff_eq] at z
      subst k
      cases result
      exact finalTurn safe
    split at result
    · exact ordinary_ok ih p base safe result
    rename_i nz
    split at result
    · rename_i exits'
      cases result
      exact exits p.white safe exits'
    · rw [beq_iff_eq] at nz
      exact forced_ok ih p safe (Nat.testBit_log2 nz) result
  · contradiction

end Renju.Lower.Stream
