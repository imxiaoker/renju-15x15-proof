import Lower.StraightThree

/-! Correctness of the intersection tests for tags 253 and 248. -/
namespace Renju.Lower.Straight
open Seg Geometry ReplyMap

/-- The constraints at an actual Black move b. The witness w need not
be vacant if no active window asks for a block. -/
def Defense (B W b w : Nat) : Prop :=
  (∀ i, Unblocked B W i → weight B i = 3 → High B W b w i) ∧
  (∀ i, Unblocked B W i → weight B i = 2 → Low B W b w i)

private theorem open_parts {B W : Nat} {s : Span} (o : openBand s B W = true) :
    B &&& s.tips = 0 ∧ W &&& s.tips = 0 := by
  simp only [openBand,Bool.and_eq_true,beq_iff_eq,clear_union] at o
  exact ⟨o.1.2.1,o.2⟩

private theorem open_sub {B W b w : Nat} {s : Span}
    (o : openBand s (B ||| bit b) (W ||| bit w) = true) :
    openBand s B W = true := by
  simp only [openBand,Bool.and_eq_true,beq_iff_eq,not_blocked] at o ⊢
  exact ⟨⟨o.1.1,o.1.2.1⟩,o.2.1⟩

private theorem mid_iff {i b : Nat} (hi : i < 900)
    (e : (line i).tips.testBit b = false) :
    (line i).mid.testBit b = (line i).cells.testBit b := by
  rw [get hi] at e ⊢
  simp only [make,Nat.testBit_or,Bool.or_eq_false_iff] at e
  simp only [make,without_test,e.1,Bool.not_false,Bool.and_true]

private theorem unblocked_sub {B W b w i : Nat}
    (h : Unblocked (B ||| bit b) (W ||| bit w) i) : Unblocked B W i :=
  ⟨h.bound,h.valid,(not_blocked.mp h.noWhite).1⟩

private theorem vacancy_sub {S W w x : Nat} (v : Vacant S (W ||| bit w) x) :
    Vacant S W x := by
  have hw := v.2.2
  rw [Nat.testBit_or,Bool.or_eq_false_iff] at hw
  exact ⟨v.1,v.2.1,hw.1⟩

theorem Defense.clear_after {B W b w : Nat} (d : Defense B W b w)
    (sep : W &&& B = 0) (now : clear B W = true) (vb : Vacant B W b)
    (vw : Vacant (B ||| bit b) W w) :
    clear (B ||| bit b) (W ||| bit w) = true := by
  have post : (W ||| bit w) &&& (B ||| bit b) = 0 :=
    not_blocked.mpr ⟨white_add sep vb.2.2,vw.2.1⟩
  rw [clear,beq_iff_eq,disjoint]
  intro x hx
  have vx := free_iff.mp hx
  apply Bool.eq_false_iff.mpr
  intro win
  obtain ⟨_,a,p,ex⟩ := (wins_iff _ _).mp win
  have t := threat_of post vx ex
  have bHit : (line (key a p)).cells.testBit b = true := by
    obtain ⟨j,eq⟩ := gap_in_line now (vacancy_sub vx) ex
    rw [← eq]
    exact contains_key (base_inside (ex.1.1 0).1) j
  have n := t.weight_eq
  rw [grow t.bound vb.2.1,ite_eq_left bHit] at n
  have high := d.1 _ (unblocked_sub t.toUnblocked) (by omega)
  have hit := high.2 (not_blocked.mp t.noEdge).1 (by simp [bHit,vb.2.1])
  rw [without_test,Bool.and_eq_true] at hit
  exact Bool.false_ne_true ((not_blocked.mp t.noWhite).2.symm.trans hit.1)

theorem Defense.closed_after {B W b w : Nat} (d : Defense B W b w)
    (vb : Vacant B W b) (a : Direction) (p : Nat)
    (o : OpenSix (B ||| bit b) (W ||| bit w) a p) (x : Nat)
    (v : Vacant (B ||| bit b) (W ||| bit w) x) :
    ¬ Fills (B ||| bit b) x a p := by
  intro f
  have z := trap_of v o f
  have op := open_sub z.opened
  have u := unblocked_sub z.toUnblocked
  have n := z.weight_eq
  rw [grow z.bound vb.2.1] at n
  cases e : (line (key a p)).cells.testBit b with
  | false =>
    simp only [e,Bool.false_eq_true,ite_false] at n
    exact (d.1 _ u (by omega)).1 op
  | true =>
    simp only [e,ite_true] at n
    have tips := open_parts z.opened
    have noB := (not_blocked.mp tips.1).2
    have noW := (not_blocked.mp tips.2).2
    have miss := (not_blocked.mp z.noWhite).2
    have hit := d.2 _ u (by omega) op (by simp [mid_iff z.bound noB,e,vb.2.1])
    simp [Nat.testBit_or,mid_iff z.bound noW,miss,noW] at hit

private theorem bounded_add {B b : Nat} (bound : B < 2^225) (hb : b < 225) :
    B ||| bit b < 2^225 := by
  apply Nat.or_lt_two_pow bound
  simp only [bit,Nat.shiftLeft_eq,Nat.one_mul]
  exact Nat.pow_lt_pow_right (by decide) hb

theorem Defense.safe_after {B W b w : Nat} (d : Defense B W b w)
    (bound : B < 2^225) (sep : W &&& B = 0) (now : clear B W = true)
    (space : Room B W) (vb : Vacant B W b) (vw : Vacant (B ||| bit b) W w) :
    Holds 2 (B ||| bit b) (W ||| bit w) :=
  safeOfRoom (bounded_add bound vb.1) (not_blocked.mpr ⟨white_add sep vb.2.2,vw.2.1⟩)
    (d.clear_after sep now vb vw) (space b w) (d.closed_after vb)

theorem base_defense {s : Hist} {B W b w : Nat} (gs : s.Good B W)
    (vb : Vacant B W b) (h : Permits (base s B W) b w) : Defense B W b w := by
  rw [base,run_iff vb.1] at h
  exact ⟨fun i u n => h.1.2 i u.bound (gs.member u (by decide : 3 ≤ 4) n),
    fun i u n => h.2 i u.bound (gs.member u (by decide : 2 ≤ 4) n)⟩

theorem quiet3_sound {s : Hist} {B W : Nat} (gs : s.Good B W)
    (bound : B < 2^225) (sep : W &&& B = 0) (now : clear B W = true)
    (space : Room B W) (ok : quiet3 s B W = true) : Holds 3 B W := by
  rw [Holds]
  intro b vb
  obtain ⟨w,vw,h⟩ := ReplyMap.choose space ok vb
  exact ⟨noWin now b vb,fun _ => Or.inr ⟨w,vw,Or.inr
    ((base_defense gs vb h).safe_after bound sep now space vb vw)⟩⟩


/-! A surviving old obligation cannot ask White to play on the extra
Black stone. If the old witness was taken, every such obligation has
disappeared and any vacant square is an admissible substitute. -/

theorem Defense.replace_occupied {B W b w : Nat} (d : Defense B W b w)
    (occ : B.testBit w = true) (t : Nat) : Defense B W b t := by
  constructor
  · intro i u n
    have h := d.1 i u n
    refine ⟨h.1,?_⟩
    intro edges m
    have z := h.2 edges m
    simp [occ] at z
  · intro i u n op m
    have h := d.2 i u n op m
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with g|tip
    · simp [occ] at g
    · exact False.elim (Bool.false_ne_true
        ((disjoint.mp (open_parts op).1 _ tip).symm.trans occ))

private theorem same_gaps {B m u : Nat} (outside : m.testBit u = false) :
    without m (B ||| bit u) = without m B := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases e : u = j
  · subst j; simp [outside]
  · simp [Nat.testBit_or,e]

private theorem open_smaller {B W u : Nat} {s : Span}
    (h : openBand s (B ||| bit u) W = true) : openBand s B W = true := by
  simp only [openBand,Bool.and_eq_true,beq_iff_eq,not_blocked] at h ⊢
  exact ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩

private theorem high_remains {B W b w i u : Nat} (d : High B W b w i)
    (outside : (line i).cells.testBit u = false) : High (B ||| bit u) W b w i := by
  refine ⟨fun o => d.1 (open_smaller o),?_⟩
  intro edge
  rw [same_gaps outside]
  exact d.2 (not_blocked.mp edge).1

private theorem low_remains {B W b w i u : Nat} (hi : i < 900)
    (d : Low B W b w i) (outside : (line i).cells.testBit u = false) :
    Low (B ||| bit u) W b w i := by
  intro op
  have mid : (line i).mid.testBit u = false := by
    rw [get hi] at outside ⊢
    simp only [make] at outside ⊢
    rw [without_test,outside]
    rfl
  rw [same_gaps mid]
  exact d (open_smaller op)

private theorem promoted {s : Hist} {B W u b w : Nat} (gs : s.Good B W)
    (vu : Vacant B W u) (vb : Vacant B W b)
    (h : Permits (add s B W u (base s B W)) b w) :
    Defense (B ||| bit u) W b w := by
  simp only [add,run_iff vb.1,Nat.testBit_and,Bool.and_eq_true] at h
  have old := base_defense gs vb h.1.1
  constructor
  · intro i fresh n
    have orig : Unblocked B W i := ⟨fresh.bound,fresh.valid,fresh.noWhite⟩
    rw [grow fresh.bound vu.2.1] at n
    cases e : (line i).cells.testBit u with
    | true =>
      rw [ite_eq_left e] at n
      exact h.1.2 i fresh.bound ⟨gs.member orig (by decide : 2 ≤ 4) (by omega),
        (touched_bit fresh.bound vu.1).trans e⟩
    | false =>
      simp only [e,Bool.false_eq_true,ite_false] at n
      exact high_remains (old.1 i orig (by omega)) e
  · intro i fresh n
    have orig : Unblocked B W i := ⟨fresh.bound,fresh.valid,fresh.noWhite⟩
    rw [grow fresh.bound vu.2.1] at n
    cases e : (line i).cells.testBit u with
    | true =>
      rw [ite_eq_left e] at n
      exact h.2 i fresh.bound ⟨gs.member orig (by decide : 1 ≤ 4) (by omega),
        (touched_bit fresh.bound vu.1).trans e⟩
    | false =>
      simp only [e,Bool.false_eq_true,ite_false] at n
      exact low_remains fresh.bound (old.2 i orig (by omega)) e

private theorem blank_run {B W b w H L : Nat} {d : Table} (hb : b < 225)
    (highNone : ∀ i, i < 900 → H.testBit i ≠ true)
    (lowNone : ∀ i, i < 900 → L.testBit i ≠ true) (ok : Permits d b w) :
    Permits (run B W H L d) b w :=
  (run_iff hb).mpr ⟨⟨ok,fun i hi h => False.elim (highNone i hi h)⟩,
    fun i hi h => False.elim (lowNone i hi h)⟩

private theorem not_touched {m n u : Nat} (hu : u < 225)
    (away : (Bundle.scan m (fun i => (line i).cells)).testBit u = false)
    (subm : ∀ i, n.testBit i = true → m.testBit i = true)
    (i : Nat) (hi : i < 900) : (n &&& touched u).testBit i ≠ true := by
  intro mem
  rw [Nat.testBit_and,Bool.and_eq_true] at mem
  have out := Bundle.scan_clear.mp away i hi (subm i mem.1)
  exact Bool.false_ne_true (out.symm.trans ((touched_bit hi hu).symm.trans mem.2))

private theorem no_new_windows {s : Hist} {B W u b w : Nat} (hu : u < 225) (hb : b < 225)
    (away : (Bundle.scan (s.t ||| s.o) (fun i => (line i).cells)).testBit u = false)
    (h : Permits (base s B W) b w) :
    Permits (add s B W u (base s B W)) b w := by
  unfold add
  apply blank_run hb _ _ h
  · exact not_touched hu away (fun i t => by simp [Nat.testBit_or,t])
  · exact not_touched hu away (fun i t => by simp [Nat.testBit_or,t])

theorem quietExtra_base {s : Hist} {B W banned : Nat}
    (ok : quietExtra s B W = some banned) : quiet3 s B W = true := by
  unfold quietExtra at ok
  dsimp only at ok
  split at ok
  · assumption
  · contradiction

private theorem choose_extra {s : Hist} {B W u banned b : Nat}
    (space : Room B W) (vu : Vacant B W u) (vb : Vacant B W b)
    (ok : quietExtra s B W = some banned) (out : banned.testBit u = false) :
    ∃ w, Vacant (B ||| bit b) W w ∧ Permits (add s B W u (base s B W)) b w := by
  have baseOk := quietExtra_base ok
  cases e : (Bundle.scan (s.t ||| s.o) (fun i => (line i).cells)).testBit u with
  | false =>
    obtain ⟨w,vw,d⟩ := ReplyMap.choose space baseOk vb
    exact ⟨w,vw,no_new_windows vu.1 vb.1 e d⟩
  | true =>
    unfold quiet3 at baseOk
    simp only [quietExtra,baseOk,ite_true,Option.some.injEq] at ok
    rw [← ok,Bundle.scan_clear] at out
    have check := out u (by have := vu.1; omega)
      (by simp [Nat.testBit_and,free_iff.mpr vu,e])
    split at check
    · rename_i yes
      exact ReplyMap.choose space yes vb
    · simp at check

theorem quietExtra_sound {s : Hist} {B W u banned : Nat} (gs : s.Good B W)
    (bound : B < 2^225) (sep : W &&& B = 0) (now : clear (B ||| bit u) W = true)
    (space : Room (B ||| bit u) W) (vu : Vacant B W u)
    (ok : quietExtra s B W = some banned) (out : banned.testBit u = false) :
    Holds 3 (B ||| bit u) W := by
  rw [Holds]
  intro b vb
  refine ⟨noWin now b vb,fun _ => Or.inr ?_⟩
  have emptyB := vb.2.1
  rw [Nat.testBit_or,Bool.or_eq_false_iff] at emptyB
  have prior : Vacant B W b := ⟨vb.1,emptyB.1,vb.2.2⟩
  obtain ⟨w,vw,d⟩ := choose_extra (smaller_room space) vu prior ok out
  have defends := promoted gs vu prior d
  have actual : ∃ t, Vacant (B ||| bit u ||| bit b) W t ∧ Defense (B ||| bit u) W b t := by
    cases e : (B ||| bit u).testBit w with
    | true =>
      obtain ⟨t,vt⟩ := room_first space b
      exact ⟨t,vt,defends.replace_occupied e t⟩
    | false =>
      have ew := vw.2.1
      rw [Nat.testBit_or,Bool.or_eq_false_iff] at ew
      exact ⟨w,⟨vw.1,by rw [Nat.testBit_or,e,ew.2]; rfl,vw.2.2⟩,defends⟩
  obtain ⟨t,vt,proof⟩ := actual
  exact ⟨t,vt,Or.inr (proof.safe_after (bounded_add bound vu.1)
    (white_add sep vu.2.2) now space vb vt)⟩

end Renju.Lower.Straight
