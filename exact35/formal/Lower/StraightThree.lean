import Lower.Risk
import Lower.Bundle

/-! The last three Black turns. A White reply to b has to meet every
active requirement. A three-in-five has a unique other empty square.
A two-in-four can be stopped at its other interior gap or at either tip.
Only live windows and their empty cells have to be visited. -/
namespace Renju.Lower.Straight
open Seg

/-- The four alternating placements needed when White plays twice. -/
def Room (B W : Nat) : Prop :=
  ∀ b w c, ∃ t, Vacant (B ||| bit b ||| bit c) (W ||| bit w) t

theorem room_first {B W : Nat} (h : Room B W) (b : Nat) :
    ∃ w, Vacant (B ||| bit b) W w := by
  obtain ⟨w,v⟩ := h b b b
  have x := v.2.1
  have y := v.2.2
  rw [Nat.testBit_or,Bool.or_eq_false_iff] at x y
  exact ⟨w,v.1,x.1,y.1⟩

theorem smaller_room {B W u : Nat} (h : Room (B ||| bit u) W) : Room B W := by
  intro b w c
  obtain ⟨t,v⟩ := h b w c
  have x := v.2.1
  simp only [Nat.testBit_or,Bool.or_eq_false_iff] at x
  exact ⟨t,v.1,by simp [Nat.testBit_or,x.1.1.1,x.1.2,x.2],v.2.2⟩

theorem safeOfRoom {B W : Nat} (bound : B < 2^225) (sep : W &&& B = 0)
    (now : clear B W = true) (space : ∀ c, ∃ t, Vacant (B ||| bit c) W t)
    (closed : ∀ a p, OpenSix B W a p → ∀ b, Vacant B W b → ¬ Fills B b a p) :
    Holds 2 B W := by
  rw [Holds]
  intro b vb
  refine ⟨noWin now b vb, fun legal => Or.inr ?_⟩
  have choices : ∃ w, Vacant (B ||| bit b) W w ∧ Holds 1 (B ||| bit b) (W ||| bit w) := by
    apply block (space b)
    intro x y vx vy wx wy
    apply Classical.byContradiction
    intro ne
    obtain ⟨a,p,o,f,_⟩ := two_wins bound sep now vb legal vx vy wx wy ne
    exact closed a p o b vb f
  obtain ⟨w,vw,rest⟩ := choices
  exact ⟨w,vw,Or.inr rest⟩

namespace ReplyMap

structure Table where
  ok : Bool
  active : Nat
  targets : Vector Nat 225

def empty : Table := ⟨true,0,Vector.replicate 225 0⟩

@[inline] def allowed (d : Table) (b : Nat) : Nat :=
  if d.active.testBit b then d.targets[b]?.getD 0 else boardMask

def Permits (d : Table) (b w : Nat) : Prop :=
  d.ok = true ∧ (allowed d b).testBit w = true

@[inline] def record (m b : Nat) (d : Table) : Table :=
  let z := allowed d b &&& m
  ⟨d.ok, d.active ||| bit b, d.targets.setIfInBounds b z⟩

@[inline] def constrain (gaps stops : Nat) (d : Table) : Table :=
  Bundle.fold gaps (record stops) d

theorem record_iff {b w : Nat} (hb : b < 225) (m i : Nat) (d : Table) :
    Permits (record m i d) b w ↔ Permits d b w ∧ (i = b → m.testBit w = true) := by
  by_cases e : i = b
  · subst i
    simp [Permits,record,allowed,hb,Nat.testBit_or,Nat.testBit_and,and_assoc]
  · simp [Permits,record,allowed,hb,Nat.testBit_or,e]

theorem constrain_iff {b w : Nat} (hb : b < 225) (gaps stops : Nat) (d : Table) :
    Permits (constrain gaps stops d) b w ↔
    Permits d b w ∧ (gaps.testBit b = true → stops.testBit w = true) := by
  have t := Bundle.fold_iff (P := fun d => Permits d b w)
    (Q := fun i => i = b → stops.testBit w = true) (record_iff hb stops) gaps d
  rw [constrain,t]
  have hb' : b < 900 := by omega
  grind only

@[inline] def valid (B W : Nat) (d : Table) : Bool :=
  let F := free B W
  d.ok && every (d.active &&& F) fun b => without (allowed d b &&& F) (bit b) != 0

theorem choose {B W b : Nat} {d : Table}
    (space : Room B W) (ok : valid B W d = true) (vb : Vacant B W b) :
    ∃ w, Vacant (B ||| bit b) W w ∧ Permits d b w := by
  simp only [valid,Bool.and_eq_true] at ok
  cases e : d.active.testBit b with
  | false =>
    obtain ⟨w,vw⟩ := room_first space b
    exact ⟨w,vw,ok.1,by simp only [allowed,e,Bool.false_eq_true,ite_false,boardMask,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,vw.1]⟩
  | true =>
    have m : (d.active &&& free B W).testBit b = true := by
      simp [Nat.testBit_and,e,free_iff.mpr vb]
    have nz : without (allowed d b &&& free B W) (bit b) ≠ 0 := by
      have t := every_sound (x := b) ok.2 m
      simpa only [bne_iff_ne] using t
    have t := Nat.testBit_log2 nz
    rw [without_test,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at t
    have v := free_iff.mp t.1.2
    exact ⟨_,⟨v.1,by rw [Nat.testBit_or,v.2.1,t.2]; rfl,v.2.2⟩,ok.1,t.1.1⟩


@[inline] def high (B W i : Nat) (d : Table) : Table :=
  let s := line i
  if openBand s B W then {d with ok := false}
  else if B &&& s.ends == 0 then
    let gaps := without s.cells B
    constrain gaps gaps d
  else d

@[inline] def low (B W i : Nat) (d : Table) : Table :=
  let s := line i
  if openBand s B W then
    let gaps := without s.mid B
    constrain gaps (gaps ||| s.tips) d
  else d

def High (B W b w i : Nat) : Prop :=
  openBand (line i) B W ≠ true ∧
    (B &&& (line i).ends = 0 → (without (line i).cells B).testBit b = true →
      (without (line i).cells B).testBit w = true)

def Low (B W b w i : Nat) : Prop :=
  openBand (line i) B W = true → (without (line i).mid B).testBit b = true →
    (without (line i).mid B ||| (line i).tips).testBit w = true

theorem high_iff {B W b w : Nat} (hb : b < 225) (i : Nat) (d : Table) :
    Permits (high B W i d) b w ↔ Permits d b w ∧ High B W b w i := by
  unfold high High
  dsimp only
  split
  · rename_i e; simp [Permits,e]
  · rename_i e
    split
    · rename_i f
      simp [constrain_iff hb,beq_iff_eq.mp f,e]
    · rename_i f
      simp [e,mt beq_iff_eq.mpr f]

theorem low_iff {B W b w : Nat} (hb : b < 225) (i : Nat) (d : Table) :
    Permits (low B W i d) b w ↔ Permits d b w ∧ Low B W b w i := by
  unfold low Low
  dsimp only
  split
  · rename_i e; simp only [constrain_iff hb,e,true_implies]
  · rename_i e; simp [e]

/-- The live high and low masks are the three- and two-stone windows.
In the hidden-stone case they are just the newly promoted windows. -/
def run (B W hi lo : Nat) (d : Table) : Table :=
  Bundle.fold lo (low B W) (Bundle.fold hi (high B W) d)

theorem run_iff {B W b w hi lo : Nat} {d : Table} (hb : b < 225) :
    Permits (run B W hi lo d) b w ↔
      (Permits d b w ∧ ∀ i, i < 900 → hi.testBit i = true → High B W b w i) ∧
      ∀ i, i < 900 → lo.testBit i = true → Low B W b w i := by
  have h := Bundle.fold_iff (P := fun d => Permits d b w) (Q := High B W b w)
    (high_iff hb) hi d
  have l := Bundle.fold_iff (P := fun d => Permits d b w) (Q := Low B W b w)
    (low_iff hb) lo (Bundle.fold hi (high B W) d)
  rw [run,l,h]

def base (s : Hist) (B W : Nat) := run B W s.h s.t empty

def add (s : Hist) (B W u : Nat) (d : Table) : Table :=
  let hit := touched u
  run (B ||| bit u) W (s.t &&& hit) (s.o &&& hit) d


end ReplyMap

open ReplyMap

/-- Tag 253. The caller establishes absence of an immediate Black win. -/
def quiet3 (s : Hist) (B W : Nat) : Bool := valid B W (base s B W)

/-- Tag 248. A single omitted Black stone u can introduce constraints
only in two-stone and one-stone windows containing u. Preserve the old
intersections and add just the new obligations for that cell. -/
def quietExtra (s : Hist) (B W : Nat) : Option Nat :=
  let d := base s B W
  if valid B W d then
    let candidates := (free B W) &&& Bundle.scan (s.t ||| s.o) (fun i => (line i).cells)
    some (Bundle.scan candidates fun u =>
      if valid B W (add s B W u d) then 0 else bit u)
  else none

end Renju.Lower.Straight
