import Lower.StraightTerminal

/-! Single-pass version of the last-three intersection check. Each update
tests the existence of a reply immediately. There is no second scan of
the union of active Black moves. -/
namespace Renju.Lower.Straight.Sweep
open Seg ReplyMap

abbrev Choices := Vector Nat 225
abbrev Step := Nat → Choices → Option Choices

def Plays (d : Choices) (b w : Nat) : Prop := (d[b]?.getD 0).testBit w = true

def Feasible (B W : Nat) (d : Choices) : Prop :=
  (∀ b, Vacant B W b → ∃ w, Vacant (B ||| bit b) W w ∧ Plays d b w) ∧
  (∀ b w, b < 225 → Plays d b w → Vacant B W w)

def Result (B W : Nat) (Q : Nat → Nat → Prop) (d e : Choices) : Prop :=
  (Feasible B W d → Feasible B W e) ∧
  ∀ b w, b < 225 → Plays e b w → Plays d b w ∧ Q b w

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


@[inline] private def checkHigh (B W i : Nat) (d : Choices) : Option Choices :=
  let s := line i
  if openBand s B W then none
  else if B &&& s.ends == 0 then
    let gaps := without s.cells B
    both gaps gaps d
  else some d

@[inline] private def checkLow (B W i : Nat) (d : Choices) : Option Choices :=
  let s := line i
  if openBand s B W then
    let gaps := without s.mid B
    both gaps (gaps ||| s.tips) d
  else some d

private theorem checkHigh_ok {B W : Nat} (i : Nat) (d e : Choices)
    (h : checkHigh B W i d = some e) :
    Result B W (fun b w => High B W b w i) d e := by
  simp only [checkHigh,beq_iff_eq] at h
  split at h
  · contradiction
  rename_i closed
  split at h
  · have t := both_ok (B := B) (W := W) h
    refine ⟨t.1,?_⟩
    intro b w hb hw
    have u := t.2 b w hb hw
    exact ⟨u.1,closed,fun _ => u.2⟩
  · rename_i blocked
    cases h
    exact ⟨id,fun _ _ _ p => ⟨p,closed,fun edge => False.elim (blocked edge)⟩⟩

private theorem checkLow_ok {B W : Nat} (i : Nat) (d e : Choices)
    (h : checkLow B W i d = some e) :
    Result B W (fun b w => Low B W b w i) d e := by
  simp only [checkLow] at h
  split at h
  · have t := both_ok (B := B) (W := W) h
    refine ⟨t.1,?_⟩
    intro b w hb hw
    have u := t.2 b w hb hw
    exact ⟨u.1,fun _ => u.2⟩
  · rename_i blocked
    cases h
    exact ⟨id,fun _ _ _ p => ⟨p,fun edge => False.elim (blocked edge)⟩⟩

private def initial (B W : Nat) : Choices := Vector.replicate 225 (free B W)

private theorem initial_ok {B W : Nat} (space : Room B W) : Feasible B W (initial B W) := by
  constructor
  · intro b vb
    obtain ⟨w,vw⟩ := room_first space b
    have h := vw.2.1
    rw [Nat.testBit_or,Bool.or_eq_false_iff] at h
    have prev : Vacant B W w := ⟨vw.1,h.1,vw.2.2⟩
    exact ⟨w,vw,by simp [Plays,initial,vb.1,free_iff.mpr prev]⟩
  · intro b w hb h
    apply free_iff.mp
    simpa only [Plays,initial,Vector.getElem?_eq_getElem hb,Vector.getElem_replicate,
      Option.getD_some] using h

def check (s : Hist) (B W : Nat) : Bool :=
  match visit (checkHigh B W) 900 s.h (initial B W) with
  | none => false
  | some d => (visit (checkLow B W) 900 s.t d).isSome

theorem sound {B W : Nat} {s : Hist} (gs : s.Good B W)
    (bound : B < 2^225) (sep : W &&& B = 0) (now : clear B W = true)
    (space : Room B W) (ok : check s B W = true) : Holds 3 B W := by
  unfold check at ok
  split at ok
  · contradiction
  rename_i d hd
  obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp ok
  have up := visit_ok (checkHigh_ok (B := B) (W := W)) hd
  have down := visit_ok (checkLow_ok (B := B) (W := W)) he
  rw [Holds]
  intro b vb
  obtain ⟨w,vw,m⟩ := (down.1 (up.1 (initial_ok space))).1 b vb
  obtain ⟨m',low⟩ := down.2 b w vb.1 m
  obtain ⟨_,high⟩ := up.2 b w vb.1 m'
  have ready : Defense B W b w :=
    ⟨fun i u n => high i (gs.member u (by decide : 3 ≤ 4) n),
      fun i u n => low i (gs.member u (by decide : 2 ≤ 4) n)⟩
  exact ⟨noWin now b vb,fun _ => Or.inr ⟨w,vw,
    Or.inr (ready.safe_after bound sep now space vb vw)⟩⟩

theorem covers {B W : Nat} {s : Hist} {g : Bundle}
    (gs : s.Good B W) (width : Width B W 3 0)
    (safe : NoFive B W 0 g.toGuard) (ok : check s B W = true) :
    Covers 3 B W 0 g.toGuard := by
  intro xs f
  have nil : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero f.size)
  subst xs
  exact sound gs width.black width.sep (safe [] f) (room_of_width width) ok

end Renju.Lower.Straight.Sweep
