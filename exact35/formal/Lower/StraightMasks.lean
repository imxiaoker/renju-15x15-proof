import Lower.StraightSweep

/-! Incrementally maintain open six-cell intervals and unobstructed five-cell intervals.
The two masks record only boundary conditions. Occupancy inside a window
is kept separately in the histogram. -/
namespace Renju.Lower.Seg.Filters

structure Active where
  straight : Nat
  unopposed : Nat
  deriving Inhabited

private def blackOkay (b i : Nat) : Bool :=
  !((line i).tips ||| (line i).beyond).testBit b
private def whiteOkay (w i : Nat) : Bool := !(line i).tips.testBit w
private def endOkay (b i : Nat) : Bool := !(line i).ends.testBit b

def bOkay (b : Nat) := grid (fun x => collect (blackOkay x)) b
def wOkay (w : Nat) := grid (fun x => collect (whiteOkay x)) w
def eOkay (b : Nat) := grid (fun x => collect (endOkay x)) b

@[inline] def advance (s : Active) (b w : Nat) : Active :=
  ⟨s.straight &&& bOkay b &&& wOkay w,s.unopposed &&& eOkay b⟩

@[inline] def hide (s : Active) (w : Nat) : Active :=
  ⟨s.straight &&& wOkay w,s.unopposed⟩

def init (B W : Nat) : Active :=
  ⟨collect (fun i => openBand (line i) B W),collect (unopposed B)⟩

structure Good (s : Active) (B W : Nat) : Prop where
  straight_bit : ∀ i, i < 900 → s.straight.testBit i = openBand (line i) B W
  ends_bit : ∀ i, i < 900 → s.unopposed.testBit i = unopposed B i

theorem init_good (B W : Nat) : Good (init B W) B W := by
  constructor <;> intro i hi <;> apply Bool.eq_iff_iff.mpr <;> simp only [init,collect_iff hi]

private theorem permission (f : Nat → Nat → Bool) {i b : Nat} (hi : i < 900) (hb : b < 225) :
    (grid (fun x => collect (f x)) b).testBit i = f b i := by
  rw [grid_get _ hb]
  exact Bool.eq_iff_iff.mpr (collect_iff hi)

theorem advance_good {s : Active} {B W b w : Nat} (g : Good s B W)
    (hb : b < 225) (hw : w < 225) :
    Good (advance s b w) (B ||| bit b) (W ||| bit w) := by
  constructor
  · intro i hi
    apply Bool.eq_iff_iff.mpr
    simp only [advance,Nat.testBit_and,g.straight_bit i hi,bOkay,wOkay,
      permission _ hi hb,permission _ hi hw,blackOkay,whiteOkay,openBand,
      Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,not_blocked]
    grind only
  · intro i hi
    apply Bool.eq_iff_iff.mpr
    simp only [advance,Nat.testBit_and,g.ends_bit i hi,eOkay,permission _ hi hb,
      endOkay,unopposed,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,not_blocked]

theorem hide_good {s : Active} {B W w : Nat} (g : Good s B W)
    (hw : w < 225) : Good (hide s w) B (W ||| bit w) := by
  refine ⟨?_,g.ends_bit⟩
  intro i hi
  apply Bool.eq_iff_iff.mpr
  simp only [hide,Nat.testBit_and,g.straight_bit i hi,wOkay,permission _ hi hw,
    whiteOkay,openBand,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,not_blocked]
  grind only

def project (s : Active) (q : Nat) := Bundle.project (q &&& s.unopposed)

theorem project_eq {s : Active} {B W : Nat} (g : Good s B W) (q : Nat) :
    project s q = Bundle.scan q (fun i => if unopposed B i then (line i).cells else 0) := by
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [project,Bundle.project_iff,Bundle.scan_iff]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  rw [Nat.testBit_and,Bool.and_eq_true,g.ends_bit i hi,Bundle.windows_eq]
  cases e : unopposed B i <;> simp

theorem reserve_eq {s : Active} {B W : Nat} (g : Good s B W) (h : Hist) :
    project s h.h = reserveWins h B := project_eq g _

open Straight Straight.Sweep

@[specialize] private def visit (step : Step) : Nat → Nat → Choices → Option Choices
  | 0, q, d => if q == 0 then some d else none
  | n+1, q, d =>
    if q == 0 then some d else
    let i := q.log2
    match step i d with
    | none => none
    | some e => visit step n (q ^^^ bit i) e

private theorem visit_ok {step : Step} {B W : Nat} {Q : Nat → Nat → Nat → Prop}
    (ok : ∀ i d e, step i d = some e → Result B W (Q i) d e)
    {n q : Nat} {d e : Choices} (h : visit step n q d = some e) :
    Result B W (fun b w => ∀ i, q.testBit i = true → Q i b w) d e := by
  induction n generalizing q d with
  | zero =>
    rw [visit] at h
    split at h
    · rename_i z
      rw [beq_iff_eq] at z
      subst q
      cases h
      exact ⟨id,fun _ _ _ v => ⟨v,by simp⟩⟩
    · contradiction
  | succ n ih =>
    rw [visit] at h
    split at h
    · rename_i z
      rw [beq_iff_eq] at z
      subst q
      cases h
      exact ⟨id,fun _ _ _ v => ⟨v,by simp⟩⟩
    dsimp only at h
    split at h
    · contradiction
    · rename_i a ha
      have mid := ok _ _ _ ha
      have tail := ih h
      refine ⟨fun s => tail.1 (mid.1 s),?_⟩
      intro b w hb hw
      obtain ⟨old,more⟩ := tail.2 b w hb hw
      obtain ⟨base,this⟩ := mid.2 b w hb old
      refine ⟨base,?_⟩
      intro i hi
      by_cases z : q.log2 = i
      · subst i; exact this
      · exact more i (by simp [Nat.testBit_xor,hi,z])

@[inline] private def insert (mask b : Nat) (d : Choices) : Option Choices :=
  let s := d[b]?.getD 0 &&& mask
  if s == 0 || s == bit b then none else some (d.setIfInBounds b s)

private theorem other {m b : Nat} (nz : m ≠ 0) (ne : m ≠ bit b) :
    ∃ w, m.testBit w = true ∧ b ≠ w := by
  have gap : without m (bit b) ≠ 0 := by
    intro z
    apply ne
    have h (w : Nat) (hw : m.testBit w = true) : b = w := by
      have r := congrArg (fun n : Nat => n.testBit w) z
      simpa [hw] using r
    have t := Nat.testBit_log2 nz
    have hb := h _ t
    apply Nat.eq_of_testBit_eq
    intro w
    by_cases v : b = w
    · subst w; simp [hb,t]
    cases a : m.testBit w with
    | true => exact False.elim (v (h w a))
    | false => simp [v]
  have t := Nat.testBit_log2 gap
  rw [without_test,Bool.and_eq_true,Bool.not_eq_true',bit_test,decide_eq_false_iff_not] at t
  exact ⟨_,t⟩

private theorem insert_ok {B W : Nat} (m i : Nat) (d e : Choices) (h : insert m i d = some e) :
    Result B W (fun b w => i = b → m.testBit w = true) d e := by
  unfold insert at h
  dsimp only at h
  split at h
  · contradiction
  rename_i nz
  cases h
  simp only [Bool.or_eq_true,beq_iff_eq,not_or] at nz
  have through (b w : Nat) (hb : b < 225) :
      Plays (d.setIfInBounds i (d[i]?.getD 0 &&& m)) b w ↔
        Plays d b w ∧ (i = b → m.testBit w = true) := by
    by_cases e : i = b
    · subst i
      simp [Plays,hb,Nat.testBit_and]
    · simp [Plays,hb,e]
  refine ⟨?_,fun b w hb => (through b w hb).mp⟩
  intro ready
  refine ⟨?_,fun b w hb p => ready.2 b w hb ((through b w hb).mp p).1⟩
  intro b vb
  by_cases same : i = b
  · subst i
    obtain ⟨w,mem,ne⟩ := other nz.1 nz.2
    rw [Nat.testBit_and,Bool.and_eq_true] at mem
    exact ⟨w,Fork.putOther (ready.2 b w vb.1 mem.1) ne,
      (through b w vb.1).mpr ⟨mem.1,fun _ => mem.2⟩⟩
  · obtain ⟨w,vw,p⟩ := ready.1 b vb
    exact ⟨w,vw,(through b w vb.1).mpr ⟨p,fun eq => False.elim (same eq)⟩⟩

@[inline] private def both (gaps stops : Nat) (d : Choices) : Option Choices :=
  visit (insert stops) 2 gaps d

private theorem both_ok {B W g m : Nat} {d e : Choices} (h : both g m d = some e) :
    Result B W (fun b w => g.testBit b = true → m.testBit w = true) d e := by
  have r := visit_ok (insert_ok (B := B) (W := W) m) h
  refine ⟨r.1,?_⟩
  intro b w hb hw
  obtain ⟨u,v⟩ := r.2 b w hb hw
  exact ⟨u,fun t => v b t rfl⟩


@[inline] private def high (B i : Nat) (d : Choices) : Option Choices :=
  let gaps := without (line i).cells B
  both gaps gaps d

@[inline] private def low (B i : Nat) (d : Choices) : Option Choices :=
  let gaps := without (line i).mid B
  both gaps (gaps ||| (line i).tips) d

def check (s : Hist) (B W : Nat) (m : Active) : Bool :=
  if s.h &&& m.straight != 0 then false else
    match visit (high B) 900 (s.h &&& m.unopposed) (Vector.replicate 225 (free B W)) with
    | none => false
    | some d => (visit (low B) 900 (s.t &&& m.straight) d).isSome


theorem sound {s : Hist} {m : Active} {B W : Nat} (gs : s.Good B W) (good : Good m B W)
    (bound : B < 2^225) (sep : W &&& B = 0) (now : clear B W = true)
    (space : Room B W) (ok : check s B W m = true) : Holds 3 B W := by
  unfold check at ok
  split at ok
  · contradiction
  rename_i blocked
  have blockedEq : s.h &&& m.straight = 0 := by simpa using blocked
  split at ok
  · contradiction
  rename_i d hd
  obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp ok
  have up := visit_ok (B := B) (W := W) (step := high B)
    (Q := fun i b w => (without (line i).cells B).testBit b = true →
      (without (line i).cells B).testBit w = true)
    (fun _ _ _ h => both_ok h) hd
  have down := visit_ok (B := B) (W := W) (step := low B)
    (Q := fun i b w => (without (line i).mid B).testBit b = true →
      (without (line i).mid B ||| (line i).tips).testBit w = true)
    (fun _ _ _ h => both_ok h) he
  have initWorks : Feasible B W (Vector.replicate 225 (free B W)) := by
    constructor
    · intro b vb
      obtain ⟨w,vw⟩ := room_first space b
      have h := vw.2.1
      rw [Nat.testBit_or,Bool.or_eq_false_iff] at h
      have prev : Vacant B W w := ⟨vw.1,h.1,vw.2.2⟩
      exact ⟨w,vw,by simp [Plays,vb.1,free_iff.mpr prev]⟩
    · intro b w hb h
      apply free_iff.mp
      simpa only [Plays,Vector.getElem?_eq_getElem hb,Vector.getElem_replicate,
        Option.getD_some] using h
  rw [Holds]
  intro b vb
  obtain ⟨w,vw,pw⟩ := (down.1 (up.1 initWorks)).1 b vb
  obtain ⟨pre,l⟩ := down.2 b w vb.1 pw
  obtain ⟨_,h⟩ := up.2 b w vb.1 pre
  have ready : Defense B W b w := by
    constructor
    · intro i u n
      have member : s.h.testBit i = true := gs.member u (by decide : 3 ≤ 4) n
      have shut := disjoint.mp (Nat.and_comm _ _ |>.trans blockedEq) i member
      rw [good.straight_bit i u.bound] at shut
      refine ⟨Bool.eq_false_iff.mp shut,?_⟩
      intro clearEnds
      apply h
      rw [Nat.testBit_and,Bool.and_eq_true,good.ends_bit i u.bound]
      exact ⟨member,beq_iff_eq.mpr clearEnds⟩
    · intro i u n op
      apply l
      rw [Nat.testBit_and,Bool.and_eq_true,good.straight_bit i u.bound]
      exact ⟨gs.member u (by decide : 2 ≤ 4) n,op⟩
  exact ⟨noWin now b vb,fun _ => Or.inr ⟨w,vw,
    Or.inr (ready.safe_after bound sep now space vb vw)⟩⟩

theorem covers {B W : Nat} {s : Hist} {g : Bundle} {m : Active}
    (gs : s.Good B W) (good : Good m B W) (width : Width B W 3 0)
    (safe : NoFive B W 0 g.toGuard) (ok : check s B W m = true) :
    Covers 3 B W 0 g.toGuard := by
  intro xs f
  have nil : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero f.size)
  subst xs
  exact sound gs good width.black width.sep (safe [] f) (room_of_width width) ok

end Renju.Lower.Seg.Filters
