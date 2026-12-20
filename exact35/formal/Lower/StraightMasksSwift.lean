import Lower.StraightMasks
import Lower.BundleWordsState

/-! Each three-stone window has two empty squares. The same holds for the
four internal squares of an active two-stone window. Process these two
indices together. A zero slot means that no window has restricted the
reply yet. No nonempty intersection is replaced with the zero sentinel. -/
namespace Renju.Lower.Seg.Filters

open Straight
open Straight.Sweep (Choices Step)

namespace Swift

private def Plays (d : Choices) (b w : Nat) : Prop :=
  d[b]?.getD 0 = 0 ∨ (d[b]?.getD 0).testBit w = true

private def Feasible (B W : Nat) (d : Choices) : Prop :=
  ∀ b, Vacant B W b → ∃ w, Vacant (B ||| bit b) W w ∧ Plays d b w

private def Result (B W : Nat) (Q : Nat → Nat → Prop) (d e : Choices) : Prop :=
  (Feasible B W d → Feasible B W e) ∧
  ∀ b w, b < 225 → Plays e b w → Plays d b w ∧ Q b w

@[noinline] private def unitAt (i : Nat) : Nat :=
  if i < 225 then grid bit i else bit i

private theorem unit_eq (i : Nat) : unitAt i = bit i := by
  unfold unitAt
  split
  · exact grid_get _ ‹_›
  rfl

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


@[inline] private def limit (u M : Nat) (d : Choices) : Option Choices :=
  let old := d[u]?.getD 0
  if old == 0 then some (d.setIfInBounds u M) else
  let n := old &&& M
  if n == 0 || n == unitAt u then none else some (d.setIfInBounds u n)

private theorem limit_ok {B W u M : Nat} {d e : Choices}
    (freeM : ∀ z, M.testBit z = true → Vacant B W z)
    (partner : ∃ z, M.testBit z = true ∧ u ≠ z)
    (ok : limit u M d = some e) :
    Result B W (fun b w => u = b → M.testBit w = true) d e := by
  let old := d[u]?.getD 0
  let value := if old = 0 then M else old &&& M
  have put : e = d.setIfInBounds u value ∧ ∃ z, value.testBit z = true ∧ u ≠ z := by
    unfold limit at ok
    by_cases hz : old = 0
    · have zero : d[u]?.getD 0 = 0 := hz
      simp only [zero,beq_self_eq_true,ite_true,Option.some.injEq] at ok
      rw [show value = M from ite_eq_left hz]
      exact ⟨ok.symm,partner⟩
    have nz : d[u]?.getD 0 ≠ 0 := hz
    simp only [beq_iff_eq,nz,ite_false,unit_eq,Bool.or_eq_true] at ok
    split at ok
    · contradiction
    rename_i guard
    rw [show value = old &&& M from ite_eq_right hz]
    exact ⟨(Option.some.inj ok).symm,other (not_or.mp guard).1 (not_or.mp guard).2⟩
  obtain ⟨rfl,z,pz,ne⟩ := put
  have nz : value ≠ 0 := by intro h; simp [h] at pz
  have through (b w : Nat) (hb : b < 225) :
      Plays (d.setIfInBounds u value) b w ↔
      Plays d b w ∧ (u = b → M.testBit w = true) := by
    by_cases same : u = b
    · subst b
      simp only [Plays,Vector.getElem?_eq_getElem hb,Option.getD_some,
        Vector.getElem_setIfInBounds_self,nz,false_or,true_implies]
      rw [← show old = d[u] from by simp [old,hb]]
      by_cases h : old = 0 <;> simp [value,h,Nat.testBit_and]
    simp [Plays,hb,same]
  refine ⟨?_,fun b w hb => (through b w hb).mp⟩
  intro initial b vb
  by_cases same : u = b
  · subst b
    have played : Plays (d.setIfInBounds u value) u z := Or.inr (by simp [vb.1,pz])
    have valid := freeM _ (((through u z vb.1).mp played).2 rfl)
    exact ⟨z,Fork.putOther valid ne,played⟩
  obtain ⟨w,vw,p⟩ := initial b vb
  exact ⟨w,vw,(through b w vb.1).mpr ⟨p,fun eq => False.elim (same eq)⟩⟩

@[inline] private def pair (C stops F : Nat) (d : Choices) : Option Choices :=
  let holes := C &&& F
  let u := holes.log2
  let rest := holes ^^^ unitAt u
  let v := rest.log2
  if holes == 0 || rest == 0 || rest != unitAt v then none else
    let choices := holes ||| (stops &&& F)
    match limit u choices d with
    | none => none
    | some d' => limit v choices d'

private theorem pair_ok {C stops B W : Nat} {d e : Choices}
    (ok : pair C stops (free B W) d = some e) :
    Result B W (fun b w => (C &&& free B W).testBit b = true →
      ((C &&& free B W) ||| (stops &&& free B W)).testBit w = true) d e := by
  let holes := C &&& free B W
  let u := holes.log2
  let rest := holes ^^^ bit u
  let v := rest.log2
  let M := holes ||| (stops &&& free B W)
  simp only [pair,unit_eq,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at ok
  split at ok
  · contradiction
  rename_i guard
  have good : (holes ≠ 0 ∧ rest ≠ 0) ∧ rest = bit v := by
    exact ⟨not_or.mp (not_or.mp guard).1,Classical.byContradiction (not_or.mp guard).2⟩
  have gu : holes.testBit u = true := Nat.testBit_log2 good.1.1
  have gv : rest.testBit v = true := Nat.testBit_log2 good.1.2
  have ne : u ≠ v := by
    intro eq
    rw [← eq] at gv
    simp [rest,Nat.testBit_xor,gu] at gv
  have ev : holes.testBit v = true := by simpa [rest,Nat.testBit_xor,ne] using gv
  have bound (b : Nat) (h : holes.testBit b = true) : u = b ∨ v = b := by
    by_cases t : u = b
    · exact Or.inl t
    have hit : rest.testBit b = true := by simp [rest,Nat.testBit_xor,h,t]
    rw [good.2,bit_test,decide_eq_true_eq] at hit
    exact Or.inr hit
  have clearM (z : Nat) (mem : M.testBit z = true) : Vacant B W z := by
    simp only [M,holes,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at mem
    exact free_iff.mp (mem.elim And.right And.right)
  split at ok
  · contradiction
  rename_i a ha
  have first := limit_ok (u := u) clearM ⟨v,by simp [M,Nat.testBit_or,ev],ne⟩ ha
  have last := limit_ok (u := v) clearM ⟨u,by simp [M,Nat.testBit_or,gu],Ne.symm ne⟩ ok
  refine ⟨fun init => last.1 (first.1 init),?_⟩
  intro b w hb hw
  obtain ⟨before,y⟩ := last.2 b w hb hw
  obtain ⟨original,x⟩ := first.2 b w hb before
  exact ⟨original,fun t => (bound _ t).elim x y⟩

@[inline] private def high (F i : Nat) (d : Choices) : Option Choices :=
  pair (line i).cells 0 F d

@[inline] private def low (F i : Nat) (d : Choices) : Option Choices :=
  pair (line i).mid (line i).tips F d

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


end Swift

/-- The caller can test the intersection directly in UInt64 words and need
only convert the two masks to a logical view in the correctness proof. -/
def checkSwift (B W : Nat) (blocked : Bool) (highMask lowMask : Words.Mask) : Bool :=
  if blocked then false else
    match Swift.words (Swift.high (free B W)) highMask 15 (Vector.replicate 225 0) with
    | none => false
    | some d => (Swift.words (Swift.low (free B W)) lowMask 15 d).isSome

theorem soundSwift {blocked : Bool} {highMask lowMask : Words.Mask}
    {s : Hist} {m : Active} {B W : Nat} (gs : s.Good B W) (good : Good m B W)
    (bound : B < 2^225) (sep : W &&& B = 0) (now : clear B W = true)
    (space : Room B W) (blocked_eq : blocked = (s.h &&& m.straight != 0))
    (high_eq : highMask.view = s.h &&& m.unopposed)
    (low_eq : lowMask.view = s.t &&& m.straight)
    (ok : checkSwift B W blocked highMask lowMask = true) : Holds 3 B W := by
  unfold checkSwift at ok
  rw [blocked_eq] at ok
  split at ok
  · contradiction
  rename_i blocked
  have blockedEq : s.h &&& m.straight = 0 := by simpa using blocked
  split at ok
  · contradiction
  rename_i d hd
  obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp ok
  have up := Swift.words_ok (B := B) (W := W) (step := Swift.high (free B W))
    (Q := fun i b w => ((line i).cells &&& free B W).testBit b = true →
      (((line i).cells &&& free B W) ||| (0 &&& free B W)).testBit w = true)
    (fun _ _ _ h => Swift.pair_ok h) hd
  have down := Swift.words_ok (B := B) (W := W) (step := Swift.low (free B W))
    (Q := fun i b w => ((line i).mid &&& free B W).testBit b = true →
      (((line i).mid &&& free B W) ||| ((line i).tips &&& free B W)).testBit w = true)
    (fun _ _ _ h => Swift.pair_ok h) he
  have initWorks : Swift.Feasible B W (Vector.replicate 225 0) := by
    intro b valid
    obtain ⟨w,vw⟩ := room_first space b
    exact ⟨w,vw,Or.inl (by simp [valid.1])⟩
  rw [Holds]
  intro b vb
  obtain ⟨w,vw,pw⟩ := down.1 (up.1 initWorks) b vb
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
      have mem : highMask.view.testBit i = true := by
        rw [high_eq,Nat.testBit_and,Bool.and_eq_true,good.ends_bit i u.bound]
        exact ⟨member,beq_iff_eq.mpr clearEnds⟩
      intro gap
      rw [without_test,Bool.and_eq_true] at gap
      have t := h i u.bound mem (by
        simp only [Nat.testBit_and,Bool.and_eq_true]
        exact ⟨gap.1,free_iff.mpr vb⟩)
      simp only [Nat.zero_and,Nat.or_zero,Nat.testBit_and,Bool.and_eq_true] at t
      simp only [without_test,Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨t.1,(free_iff.mp t.2).2.1⟩
    · intro i u n op gap
      have mem : lowMask.view.testBit i = true := by
        rw [low_eq,Nat.testBit_and,Bool.and_eq_true,good.straight_bit i u.bound]
        exact ⟨gs.member u (by decide : 2 ≤ 4) n,op⟩
      rw [without_test,Bool.and_eq_true] at gap
      have t := l i u.bound mem (by
        simp only [Nat.testBit_and,Bool.and_eq_true]
        exact ⟨gap.1,free_iff.mpr vb⟩)
      simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at t
      simp only [Nat.testBit_or,Bool.or_eq_true,without_test,Bool.and_eq_true,Bool.not_eq_true']
      exact t.elim (fun z => Or.inl ⟨z.1,(free_iff.mp z.2).2.1⟩) (fun z => Or.inr z.1)
  exact ⟨noWin now b vb,fun _ => Or.inr ⟨w,vw,
    Or.inr (ready.safe_after bound sep now space vb vw)⟩⟩

theorem coversSwift {blocked : Bool} {highMask lowMask : Words.Mask}
    {B W : Nat} {s : Hist} {g : Bundle} {m : Active}
    (gs : s.Good B W) (good : Good m B W) (width : Width B W 3 0)
    (safe : NoFive B W 0 g.toGuard) (blocked_eq : blocked = (s.h &&& m.straight != 0))
    (high_eq : highMask.view = s.h &&& m.unopposed)
    (low_eq : lowMask.view = s.t &&& m.straight)
    (ok : checkSwift B W blocked highMask lowMask = true) :
    Covers 3 B W 0 g.toGuard := by
  intro xs f
  have nil : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero f.size)
  subst xs
  exact soundSwift gs good width.black width.sep (safe [] f) (room_of_width width)
    blocked_eq high_eq low_eq ok

end Renju.Lower.Seg.Filters
