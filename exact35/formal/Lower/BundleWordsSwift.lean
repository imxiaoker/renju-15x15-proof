import Lower.BundleWordsDirect
import Lower.BundleWordsDoubles
import Lower.StraightMasksSwift

/-! The same checkpoint interface with direct scans for tags 252 and
253. At rank zero reply guards need not be materialized. -/
namespace Renju.Lower.WordsSwift
open Seg hiding Position

abbrev Position := WordsDirect.Position
abbrev Output := WordsDirect.Output
abbrev Step := WordsDirect.Step
abbrev Sound := WordsDirect.Sound
abbrev byte := WordsDirect.byte
abbrev muted := WordsDirect.muted

def sweep (s : Words.Hist) (m : WordsDirect.Boundaries) (B W : Nat) : Bool :=
  Seg.Filters.checkSwift B W (!(s.rawH.block m.straight).isEmpty)
    (s.rawH.block m.unopposed) (s.rawT.block m.straight)

theorem sweep_sound {s : Words.Hist} {m : WordsDirect.Boundaries} {B W : Nat} {g : Bundle}
    (gs : s.view.Good B W) (good : Seg.Filters.Good m.view B W)
    (width : Seg.Width B W 3 0) (safe : NoFive B W 0 g.toGuard)
    (ok : sweep s m B W = true) : Covers 3 B W 0 g.toGuard := by
  refine Seg.Filters.coversSwift gs good width safe ?_ ?_ ?_ ok
  · rw [Words.Mask.isEmpty_eq,Words.Mask.block_view]
    rfl
  · exact Words.Mask.block_view _ _
  · exact Words.Mask.block_view _ _


@[inline] def legalReply (a : Position) (b w : Nat) : Bool :=
  w < 225 && w != b && !a.B.testBit w && !a.W.testBit w

theorem vacant {a : Position} {b w : Nat} (h : legalReply a b w = true) :
    Vacant (a.B ||| bit b) a.W w := by
  simp only [legalReply,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,
    Bool.not_eq_true'] at h
  exact ⟨h.1.1.1,by simp [Nat.testBit_or,Ne.symm h.1.1.2,h.1.2],h.2⟩

@[inline] def reserve (g : Bundle) (r w : Nat) : Bundle :=
  if r == 0 then .empty else g.reservePoint w

private theorem explicit_at {B W k r b w : Nat} {g : Bundle}
    (h : Explicit k B W r b (g.reservePoint w).toGuard) :
    Explicit k B W r b (reserve g r w).toGuard := by
  unfold reserve
  split
  · rename_i z
    rw [beq_iff_eq] at z
    subst r
    intro xs f
    have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero f.size)
    subst xs
    exact h [] ⟨f.size,f.free,Bundle.accepts_iff.mpr (Bundle.accepts_nil _)⟩
  · exact h

def single (data : ByteArray) (step : Step) (a : Position) (r b c : Nat) : Output :=
  let w := byte data c
  if w == 254 then
    if foul (a.B ||| bit b) a.W b then some (c+1,⟨free a.B a.W,0,0,0⟩) else none
  else if legalReply a b w then
    match step (a.quickPlay b w) r (c+1) with
    | some (d,g) => some (d,reserve g r w)
    | none => none
  else none

theorem single_ok {data : ByteArray} {step : Step} {a : Position} {k r b c d : Nat} {g : Bundle}
    (ih : Sound step k) (p : a.Good (k+1) r) (v : Vacant a.B a.W b)
    (h : single data step a r b c = some (d,g)) :
    Explicit k a.B a.W r b g.toGuard := by
  unfold single at h
  dsimp only at h
  split at h
  · split at h
    · rename_i bad
      cases h
      intro xs f
      apply explicitFoul bad xs
      exact ⟨f.size,f.free,(Bundle.accepts_iff.mp f.ok).1,by simp⟩
    · contradiction
  split at h
  · rename_i t
    split at h
    · rename_i q e child
      cases h
      have t' := vacant t
      apply explicit_at
      rw [Bundle.reserve_guard]
      exact explicitReply t' (.inr (ih (p.quickStep v t') child))
    · contradiction
  · contradiction

def visit (data : ByteArray) (step : Step) (a : Position) (r c m : Nat)
    (g h : Bundle) : Output :=
  match Bundle.visit m (single data step a r) c with
  | some (d,t) => some (d,(g.meet h).meet t)
  | none => none

theorem visit_ok {data : ByteArray} {step : Step} {a : Position} {k r c d m : Nat}
    {g h t : Bundle} (ih : Sound step k) (p : a.Good (k+1) r)
    (safe : NoFive a.B a.W r g.toGuard)
    (others : ∀ b, Vacant a.B a.W b → m.testBit b = false → Explicit k a.B a.W r b h.toGuard)
    (result : visit data step a r c m g h = some (d,t)) :
    Covers (k+1) a.B a.W r t.toGuard := by
  unfold visit at result
  split at result
  · rename_i d' z e
    cases result
    apply allExplicit
    · intro xs f
      have l := (Bundle.fits_meet_iff.mp f).1
      exact safe xs (Bundle.fits_meet_iff.mp l).1
    intro b v xs f
    obtain ⟨l,w⟩ := Bundle.fits_meet_iff.mp f
    cases sel : m.testBit b with
    | false => exact others b v sel xs (Bundle.fits_meet_iff.mp l).2
    | true =>
      have one : Explicit k a.B a.W r b z.toGuard :=
        Bundle.visit_explicit e v.1 sel fun _ _ _ t => single_ok ih p v t
      exact one xs w
  · contradiction

def common (data : ByteArray) (step : Step) (a : Position) (r c : Nat) (g : Bundle) : Output :=
  match muted data step a r c with
  | some (d,h) => visit data step a r d (h.avoid &&& free a.B a.W) g h.pull
  | none => none

theorem common_ok {data : ByteArray} {step : Step} {a : Position} {k r c d : Nat}
    {g t : Bundle} (ih : Sound step k) (p : a.Good (k+1) r)
    (safe : NoFive a.B a.W r g.toGuard)
    (result : common data step a r c g = some (d,t)) :
    Covers (k+1) a.B a.W r t.toGuard := by
  unfold common at result
  split at result
  · rename_i c' h e
    apply visit_ok ih p safe _ result
    intro b v out
    have avoid : h.avoid.testBit b = false := by simpa [Nat.testBit_and,free_iff.mpr v] using out
    exact Bundle.hidden (WordsDirect.muted_ok ih p e) avoid
  · contradiction

def forced (data : ByteArray) (step : Step) (a : Position) (k r c u : Nat)
    (g : Bundle) : Output :=
  if k == 1 && byte data c == 251 then
    if WordsDirect.pairClear a.p a.m u then
      some (c+1,(g.meet (WordsDirect.pairLimits a.p a.m r u false)).reservePoint u)
    else none
  else
    match single data step a r u c with
    | some (d,h) => some (d,(g.meet h).reservePoint u)
    | none => none

theorem forced_ok {data : ByteArray} {step : Step} {a : Position} {k r u c d : Nat}
    {g t : Bundle} (ih : Sound step k) (p : a.Good (k+1) r)
    (safe : NoFive a.B a.W r g.toGuard)
    (hit : (winsForWhite a.q.view a.B a.W).testBit u = true)
    (result : forced data step a k r c u g = some (d,t)) :
    Covers (k+1) a.B a.W r t.toGuard := by
  unfold forced at result
  simp only [WordsDirect.pairLimits_eq,WordsDirect.clear_eq] at result
  split at result
  · rename_i test
    rw [Bool.and_eq_true,beq_iff_eq] at test
    have eq : k = 1 := test.1
    subst k
    split at result
    · rename_i check
      cases result
      exact Filters.forced_sound p.black p.white p.masks p.width safe hit check
    · contradiction
  · split at result
    · rename_i d' e h
      cases result
      exact oneExit p.white hit safe (single_ok ih p (white_hit p.white hit).1 h)
    · contradiction

def ordinary (data : ByteArray) (step : Step) (a : Position) (k r c : Nat)
    (g : Bundle) : Output :=
  let tag := byte data c
  if k == 1 && WordsDirect.pairClear a.p a.m 225 then
    let tight := r != 0 && tag == 249
    some ((if tight then c+1 else c),g.meet (WordsDirect.pairLimits a.p a.m r 225 tight))
  else if k == 2 && r == 0 && tag == 253 then
    if sweep a.p a.m a.B a.W then some (c+1,g) else none
  else if k == 2 && r == 1 && tag == 248 then
    match Straight.quietExtra a.p.oneToThree a.B a.W with
    | some blocked => some (c+1,g.meet ⟨blocked,0,0,0⟩)
    | none => none
  else if tag == 252 && k >= 2 && k <= 4 then
    let (m,h) := WordsDirect.Doubles.spoilers a.p a.q a.B a.W r a.m
    visit data step a r (c+1) m g h
  else if tag == 255 then
    visit data step a r (c+1) (free a.B a.W) g .empty
  else common data step a r c g

set_option maxHeartbeats 700000 in
theorem ordinary_ok {data : ByteArray} {step : Step} {a : Position} {k r c d : Nat}
    {g t : Bundle} (ih : Sound step k) (p : a.Good (k+1) r)
    (base : Filters.immediate a.p.view a.m.view = true) (safe : NoFive a.B a.W r g.toGuard)
    (result : ordinary data step a k r c g = some (d,t)) :
    Covers (k+1) a.B a.W r t.toGuard := by
  unfold ordinary at result
  simp only [WordsDirect.pairLimits_eq,WordsDirect.clear_eq,
    Words.Hist.extra_eq,WordsDirect.Doubles.spoilers_eq p.white] at result
  have black := p.black
  have white := p.white
  split at result
  · rename_i z
    rw [Bool.and_eq_true,beq_iff_eq] at z
    obtain ⟨rfl,ok⟩ := z
    cases result
    exact Filters.pair_sound black p.masks p.width safe ok
  split at result
  · rename_i z
    simp only [Bool.and_eq_true,beq_iff_eq] at z
    obtain ⟨⟨rfl,rfl⟩,_⟩ := z
    split at result
    · rename_i ok
      cases result
      exact sweep_sound black p.masks p.width safe ok
    · contradiction
  split at result
  · rename_i z
    simp only [Bool.and_eq_true,beq_iff_eq] at z
    obtain ⟨⟨rfl,rfl⟩,_⟩ := z
    cases ok : Straight.quietExtra a.p.view a.B a.W with
    | some blocked =>
      rw [ok] at result
      cases result
      exact Straight.covers248 black p.width safe ok
    | none => simp only [ok, reduceCtorEq] at result
  split at result
  · rename_i z
    simp only [Bool.and_eq_true,decide_eq_true_eq] at z
    have ge : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) z.1.2
    exact visit_ok ih p safe (Filters.spoilers_sound black white p.masks p.width ge base) result
  split at result
  · apply visit_ok ih p safe _ result
    intro b v bad
    exact False.elim (Bool.false_ne_true (bad.symm.trans (free_iff.mpr v)))
  · exact common_ok ih p safe result

def node (data : ByteArray) (step : Step) (a : Position) (k r c : Nat) : Output :=
  if WordsDirect.immediate a.p a.m then
    let g := WordsDirect.safety a.p a.m r
    if k == 0 then some (c,g) else
    let targets := WordsDirect.white a.q a.B a.W
    if targets == 0 then ordinary data step a k r c g
    else if twoEmpty targets then some (c,reserveAll g targets)
    else forced data step a k r c targets.log2 g
  else none

theorem node_ok {data : ByteArray} {step : Step} {a : Position} {k r c d : Nat} {t : Bundle}
    (ih : Sound step k) (p : a.Good (k+1) r)
    (result : node data step a k r c = some (d,t)) :
    Covers (k+1) a.B a.W r t.toGuard := by
  unfold node at result
  simp only [WordsDirect.safety_eq] at result
  split at result
  · rename_i base
    rw [WordsDirect.immediate_eq] at base
    have safe := Filters.safety_sound (r := r) p.black p.masks p.width.sep base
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
      rw [WordsDirect.white_eq] at exits' ⊢
      exact exits p.white safe exits'
    · rw [beq_iff_eq,WordsDirect.white_eq] at nz
      rw [WordsDirect.white_eq] at result
      exact forced_ok ih p safe (Nat.testBit_log2 nz) result
  · contradiction

def oriented (data : ByteArray) (step : Step) (a : Position) (k c : Nat) : Output :=
  let t := byte data (c+1)
  let B := D4.reorient t a.B
  let W := D4.reorient t a.W
  if t < 8 && byte data (c+2) != 250 && ample B W (k+1) then
    match node data step (WordsDirect.Position.initial B W) k 0 (c+2) with
    | some (d,_) => some (d,.empty)
    | none => none
  else none

theorem oriented_ok {data : ByteArray} {step : Step} {a : Position} {k c d : Nat}
    {g : Bundle} (ih : Sound step k) (p : a.Good (k+1) 0)
    (h : oriented data step a k c = some (d,g)) :
    Covers (k+1) a.B a.W 0 g.toGuard := by
  unfold oriented at h
  dsimp only at h
  split at h
  · rename_i cond
    rw [Bool.and_eq_true] at cond
    split at h
    · rename_i _ _ result
      have ok := onBoard (node_ok ih (WordsDirect.Position.initial_ok cond.2) result)
      intro xs f
      have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero f.size)
      subst xs
      exact (D4.holds_iff _ p.width.black p.width.white).mpr ok
    · cases h
  · cases h

/-- Orientation is consumed by a nonrecursive wrapper. All recursive
calls through a reply, including common replies, decrease the budget. -/
def walk (data : ByteArray) : Nat → Step
  | 0, _, _, c => some (c,.empty)
  | k+1, a, r, c =>
    let next := walk data k
    let result :=
      if k >= 3 && r == 0 && byte data c == 250 && !twoEmpty (WordsDirect.white a.q a.B a.W) then
        oriented data next a k c
      else node data next a k r c
    match result with
    | some (d,g) => some (d,if r == 0 then .empty else g.clip a.B a.W)
    | none => none

theorem sound (data : ByteArray) (k : Nat) : Sound (walk data k) k := by
  induction k with
  | zero =>
    intro _ _ _ _ _ _ _ _ _
    exact trivial
  | succ k ih =>
    intro a r c d g p h
    rw [walk] at h
    split at h
    · rename_i d' t res
      cases h
      suffices proved : Covers (k+1) a.B a.W r t.toGuard by
        split
        · rename_i zero
          rw [beq_iff_eq] at zero
          subst r
          intro xs f
          have n := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero f.size)
          subst xs
          exact onBoard proved
        · exact Bundle.covers_clip_iff.mpr proved
      split at res
      · rename_i z
        simp only [Bool.and_eq_true,beq_iff_eq] at z
        have eq : r = 0 := z.1.1.2
        subst r
        exact oriented_ok ih p res
      · exact node_ok ih p res
    · cases h

/-- The endpoint is checked even for a subtree cut from the middle of a
larger certificate. An incorrect offset cannot supply missing moves. -/
def check (data : ByteArray) (k B W c stop : Nat) : Bool :=
  c <= stop && stop <= data.size && ample B W k &&
    match walk data k (WordsDirect.Position.initial B W) 0 c with
    | some (d,_) => d == stop
    | none => false

theorem check_sound {data : ByteArray} {k B W c stop : Nat}
    (h : check data k B W c stop = true) : Holds k B W := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨_,width⟩,read⟩ := h
  split at read
  · rename_i _ _ result
    exact onBoard (sound data k (WordsDirect.Position.initial_ok width) result)
  · cases read

theorem after_six {data : ByteArray} {b e c : Nat}
    (h : check data 14 (B6 b e) (W6 b e) c data.size = true) :
    Holds 14 (B6 b e) (W6 b e) := check_sound h

end Renju.Lower.WordsSwift
