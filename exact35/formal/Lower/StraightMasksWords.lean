import Lower.StraightMasks
import Lower.BundleWordsState

/-! Dispatch the last-three check directly on the surviving machine words.
The two checks on the empty squares of a single interval still use board
coordinates, independent of the histogram representation. -/
namespace Renju.Lower.Seg.Filters

open Straight Straight.Sweep

namespace Reduced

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

private theorem tail_bit (q : UInt64) (i : Nat) (ne : q.log2.toNat ≠ i)
    (hit : q.toNat.testBit i = true) :
    (q ^^^ ((1 : UInt64) <<< q.log2)).toNat.testBit i = true := by
  have nz : q.toNat ≠ 0 := by intro z; simp [z] at hit
  have limit : q.log2.toNat < 64 := (Nat.log2_lt nz).mpr q.toNat_lt
  have bound : 2^q.log2.toNat < 2^64 := Nat.pow_lt_pow_right (by decide) limit
  rw [UInt64.toNat_xor,UInt64.toNat_shiftLeft,UInt64.toNat_one,Nat.mod_eq_of_lt limit,
    Nat.one_shiftLeft,Nat.mod_eq_of_lt bound,Nat.testBit_xor,hit,Nat.testBit_two_pow,
    decide_eq_false ne]
  rfl

@[specialize] private def chunk (step : Step) (offset : Nat) :
    Nat → UInt64 → Choices → Option Choices
  | 0, q, d => if q == 0 then some d else none
  | n+1, q, d =>
    if q == 0 then some d else
    let i := q.log2
    match step (offset + i.toNat) d with
    | none => none
    | some e => chunk step offset n (q ^^^ ((1 : UInt64) <<< i)) e

private theorem chunk_ok {step : Step} {B W : Nat} {Q : Nat → Nat → Nat → Prop}
    (ok : ∀ i d e, step i d = some e → Result B W (Q i) d e)
    {n j : Nat} {q : UInt64} {d e : Choices} (h : chunk step j n q d = some e) :
    Result B W (fun b w => ∀ i, q.toNat.testBit i = true → Q (j+i) b w) d e := by
  induction n generalizing q d with
  | zero =>
    rw [chunk] at h
    split at h
    · rename_i z
      rw [beq_iff_eq] at z
      subst q
      cases h
      exact ⟨id,fun _ _ _ v => ⟨v,by simp⟩⟩
    · contradiction
  | succ n ih =>
    rw [chunk] at h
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
      by_cases z : q.log2.toNat = i
      · subst i; exact this
      · exact more i (tail_bit q i z hi)

@[specialize] private def words (step : Step) (m : Words.Mask) :
    Nat → Choices → Option Choices
  | 0, d => some d
  | j+1, d =>
    let q := m.get j
    if q == 0 then words step m j d else
    match chunk step (64*j) 64 q d with
    | none => none
    | some e => words step m j e

private theorem word_result {step : Step} {B W : Nat} {Q : Nat → Nat → Nat → Prop}
    (ok : ∀ i d e, step i d = some e → Result B W (Q i) d e)
    {n : Nat} {m : Words.Mask} {d e : Choices} (h : words step m n d = some e) :
    Result B W (fun b w => ∀ j, j < n → ∀ i, (m.get j).toNat.testBit i = true →
      Q (64*j+i) b w) d e := by
  induction n generalizing d with
  | zero =>
    rw [words] at h
    cases h
    exact ⟨id,fun _ _ _ v => ⟨v,by simp⟩⟩
  | succ n ih =>
    rw [words] at h
    split at h
    · rename_i z
      rw [beq_iff_eq] at z
      have tail := ih h
      refine ⟨tail.1,?_⟩
      intro b w hb hw
      obtain ⟨old,more⟩ := tail.2 b w hb hw
      refine ⟨old,?_⟩
      intro j hj i hi
      by_cases same : j = n
      · subst j; simp [z] at hi
      · exact more j (by omega) i hi
    split at h
    · contradiction
    · rename_i x hx
      have mid := chunk_ok ok hx
      have tail := ih h
      refine ⟨fun s => tail.1 (mid.1 s),?_⟩
      intro b w hb hw
      obtain ⟨old,more⟩ := tail.2 b w hb hw
      obtain ⟨base,this⟩ := mid.2 b w hb old
      refine ⟨base,?_⟩
      intro j hj
      by_cases same : j = n
      · subst j; exact this
      · exact more j (by omega)

private theorem words_ok {step : Step} {B W : Nat} {Q : Nat → Nat → Nat → Prop}
    (ok : ∀ i d e, step i d = some e → Result B W (Q i) d e)
    {m : Words.Mask} {d e : Choices} (h : words step m 15 d = some e) :
    Result B W (fun b w => ∀ i, i < 900 → m.view.testBit i = true → Q i b w) d e := by
  have r := word_result ok h
  refine ⟨r.1,?_⟩
  intro b w hb hw
  obtain ⟨base,more⟩ := r.2 b w hb hw
  refine ⟨base,?_⟩
  intro i hi mem
  rw [Words.Mask.view_bit hi] at mem
  have z := more (i/64) (by omega) (i%64) mem
  rwa [show 64*(i/64)+i%64 = i by omega] at z

end Reduced

/-- The caller can test the intersection directly in UInt64 words and need
only convert the two masks to a logical view in the correctness proof. -/
def checkReduced (B W : Nat) (blocked : Bool) (highMask lowMask : Words.Mask) : Bool :=
  if blocked then false else
    match Reduced.words (Reduced.high B) highMask 15 (Vector.replicate 225 (free B W)) with
    | none => false
    | some d => (Reduced.words (Reduced.low B) lowMask 15 d).isSome

theorem soundReduced {blocked : Bool} {highMask lowMask : Words.Mask}
    {s : Hist} {m : Active} {B W : Nat} (gs : s.Good B W) (good : Good m B W)
    (bound : B < 2^225) (sep : W &&& B = 0) (now : clear B W = true)
    (space : Room B W) (blocked_eq : blocked = (s.h &&& m.straight != 0))
    (high_eq : highMask.view = s.h &&& m.unopposed)
    (low_eq : lowMask.view = s.t &&& m.straight)
    (ok : checkReduced B W blocked highMask lowMask = true) : Holds 3 B W := by
  unfold checkReduced at ok
  rw [blocked_eq] at ok
  split at ok
  · contradiction
  rename_i blocked
  have blockedEq : s.h &&& m.straight = 0 := by simpa using blocked
  split at ok
  · contradiction
  rename_i d hd
  obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp ok
  have up := Reduced.words_ok (B := B) (W := W) (step := Reduced.high B)
    (Q := fun i b w => (without (line i).cells B).testBit b = true →
      (without (line i).cells B).testBit w = true)
    (fun _ _ _ h => Reduced.both_ok h) hd
  have down := Reduced.words_ok (B := B) (W := W) (step := Reduced.low B)
    (Q := fun i b w => (without (line i).mid B).testBit b = true →
      (without (line i).mid B ||| (line i).tips).testBit w = true)
    (fun _ _ _ h => Reduced.both_ok h) he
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
      apply h i u.bound
      rw [high_eq,Nat.testBit_and,Bool.and_eq_true,good.ends_bit i u.bound]
      exact ⟨member,beq_iff_eq.mpr clearEnds⟩
    · intro i u n op
      apply l i u.bound
      rw [low_eq,Nat.testBit_and,Bool.and_eq_true,good.straight_bit i u.bound]
      exact ⟨gs.member u (by decide : 2 ≤ 4) n,op⟩
  exact ⟨noWin now b vb,fun _ => Or.inr ⟨w,vw,
    Or.inr (ready.safe_after bound sep now space vb vw)⟩⟩

theorem coversReduced {blocked : Bool} {highMask lowMask : Words.Mask}
    {B W : Nat} {s : Hist} {g : Bundle} {m : Active}
    (gs : s.Good B W) (good : Good m B W) (width : Width B W 3 0)
    (safe : NoFive B W 0 g.toGuard) (blocked_eq : blocked = (s.h &&& m.straight != 0))
    (high_eq : highMask.view = s.h &&& m.unopposed)
    (low_eq : lowMask.view = s.t &&& m.straight)
    (ok : checkReduced B W blocked highMask lowMask = true) :
    Covers 3 B W 0 g.toGuard := by
  intro xs f
  have nil : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero f.size)
  subst xs
  exact soundReduced gs good width.black width.sep (safe [] f) (room_of_width width)
    blocked_eq high_eq low_eq ok

end Renju.Lower.Seg.Filters
