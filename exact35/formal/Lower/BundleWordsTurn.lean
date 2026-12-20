import Lower.BundleWordsBranch

/-! When White already has an immediate winning move and no stones are
hidden, a legal answer to the forced Black move needs no accumulated
guard. The child proof can be returned directly. -/
namespace Renju.Lower.WordsTurn
open Seg hiding Position
open WordsDirect.Position.Lanes (cut cut_eq)
open WordsBranch (paired paired_eq)
abbrev Position := WordsDirect.Position
abbrev Output := WordsDirect.Output
abbrev Step := WordsDirect.Step
abbrev Sound := WordsDirect.Sound
abbrev byte := WordsDirect.byte

def forced (data : ByteArray) (step : Step) (a : Position) (k r c u : Nat)
    (g : Bundle) : Output :=
  let w := byte data c
  if r == 0 && WordsSwift.legalReply a u w then
    step (a.nextMove u w) 0 (c+1)
  else WordsLanes.forced data step a k r c u g

theorem forced_ok {data : ByteArray} {step : Step} {a : Position} {k r u c d : Nat}
    {g t : Bundle} (ih : Sound step k) (p : a.Good (k+1) r)
    (safe : NoFive a.B a.W r g.toGuard)
    (hit : (winsForWhite a.q.view a.B a.W).testBit u = true)
    (result : forced data step a k r c u g = some (d,t)) :
    Covers (k+1) a.B a.W r t.toGuard := by
  unfold forced at result
  dsimp only at result
  split at result
  · rename_i yes
    rw [Bool.and_eq_true,beq_iff_eq] at yes
    obtain ⟨rfl,ok⟩ := yes
    have v := WordsSwift.vacant ok
    obtain ⟨hu,win⟩ := white_hit p.white hit
    have child := onBoard (ih (p.nextStep hu v) result)
    rw [WordsDirect.Position.nextMove_eq] at child
    intro xs f
    have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero f.size)
    subst xs
    exact uniqueWhite (safe [] ⟨f.size,f.free,Guard.accepts_nil _⟩) hu win
      (fun _ => ⟨_,v,.inr child⟩)
  rw [WordsLanes.forced_eq] at result
  exact WordsSwift.forced_ok ih p safe hit result

@[inline] def answers (g : Bundle) (r targets : Nat) : Bundle :=
  if r == 0 then .empty else reserveAll g targets

theorem answers_ok {t : Seg.Hist} {k B W r : Nat} {g : Bundle}
    (gt : t.Good W B) (safe : NoFive B W r g.toGuard)
    (many : twoEmpty (winsForWhite t B W) = true) :
    Covers (k+1) B W r (answers g r (winsForWhite t B W)).toGuard := by
  have solved := exits (k := k) gt safe many
  unfold answers
  split
  · rename_i zero
    rw [beq_iff_eq] at zero
    subst r
    intro xs f
    have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero f.size)
    subst xs
    exact onBoard solved
  exact solved

def sweep (s : Words.Hist) (m : WordsDirect.Boundaries) (B W : Nat) : Bool :=
  Filters.checkSwift B W (!(cut s.rawH m.straight).isEmpty)
    (cut s.rawH m.unopposed) (cut s.rawT m.straight)

theorem sweep_eq (s : Words.Hist) (m : WordsDirect.Boundaries) (B W : Nat) :
    sweep s m B W = WordsSwift.sweep s m B W := by
  simp only [sweep,cut_eq,WordsSwift.sweep]

def ordinary (data : ByteArray) (step : Step) (a : Position) (k r c : Nat) (g : Bundle) : Output :=
  if k == 2 && r == 0 && byte data c == 253 then
    if sweep a.p a.m a.B a.W then some (c+1,g) else none
  else WordsBoard.ordinary data step a k r c g

theorem ordinary_ok {data : ByteArray} {step : Step} {a : Position} {k r c d : Nat}
    {g t : Bundle} (ih : Sound step k) (p : a.Good (k+1) r)
    (base : Filters.immediate a.p.view a.m.view = true) (safe : NoFive a.B a.W r g.toGuard)
    (res : ordinary data step a k r c g = some (d,t)) : Covers (k+1) a.B a.W r t.toGuard := by
  unfold ordinary at res
  split at res
  · rename_i tag
    simp only [Bool.and_eq_true,beq_iff_eq] at tag
    obtain ⟨⟨rfl,rfl⟩,_⟩ := tag
    split at res
    · rename_i ok
      cases res
      rw [sweep_eq] at ok
      exact WordsSwift.sweep_sound p.black p.masks p.width safe ok
    contradiction
  exact WordsBoard.ordinary_ok ih p base safe res

def node (data : ByteArray) (step : Step) (a : Position) (k r c : Nat) : Output :=
  if WordsDirect.immediate a.p a.m then
    let g := WordsDirect.safety a.p a.m r
    if k == 0 then some (c,g) else
    let targets := WordsDirect.quickWhite a.q a.B a.W
    if targets == 0 then ordinary data step a k r c g
    else if paired targets then some (c,answers g r targets)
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
      rw [paired_eq,WordsDirect.quickWhite_wins p.white] at exits'
      rw [WordsDirect.quickWhite_wins p.white]
      exact answers_ok p.white safe exits'
    · rw [beq_iff_eq,WordsDirect.quickWhite_wins p.white] at nz
      rw [WordsDirect.quickWhite_wins p.white] at result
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
      if k >= 3 && r == 0 && byte data c == 250 && !paired (WordsDirect.quickWhite a.q a.B a.W) then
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

end Renju.Lower.WordsTurn
