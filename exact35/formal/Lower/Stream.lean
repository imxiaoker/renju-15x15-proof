import Lower.LastPair
import Lower.BundleVisit
import Lower.BundleFast

/-! A byte of move advice never discharges an obligation by itself. Explicit
and common replies are checked at one smaller horizon. -/
namespace Renju.Lower.Stream
open Seg

abbrev Output := Option (Nat × Bundle)
abbrev Step := Position → Nat → Nat → Output

@[inline] def byte (data : ByteArray) (c : Nat) : Nat :=
  (data[c]?.getD 255).toNat

def Sound (step : Step) (k : Nat) : Prop :=
  ∀ {a : Position} {r c d : Nat} {g : Bundle}, a.Good k r →
    step a r c = some (d,g) → Covers k a.B a.W r g.toGuard

def muted (data : ByteArray) (step : Step) (a : Position) (r c : Nat) : Output :=
  let w := byte data c
  if (free a.B a.W).testBit w then
    match step (a.quickHide w) (r+1) (c+1) with
    | some (d,g) => some (d,g.reservePoint w)
    | none => none
  else none

theorem muted_ok {data : ByteArray} {step : Step} {a : Position} {k r c d : Nat} {g : Bundle}
    (ih : Sound step k) (p : a.Good (k+1) r)
    (h : muted data step a r c = some (d,g)) :
    Universal k a.B a.W r g.toGuard := by
  unfold muted at h
  dsimp only at h
  split at h
  · rename_i v
    split at h
    · rename_i q e child
      have v' := free_iff.mp v
      cases h
      rw [Bundle.reserve_guard]
      exact reply v' (ih (p.quickShift v') child)
    · contradiction
  · contradiction

def single (data : ByteArray) (step : Step) (a : Position) (r b c : Nat) : Output :=
  let w := byte data c
  let B' := a.B ||| bit b
  if w == 254 then
    if foul B' a.W b then some (c+1,⟨free a.B a.W,0,0,0⟩) else none
  else if (free B' a.W).testBit w then
    match step (a.quickPlay b w) r (c+1) with
    | some (d,g) => some (d,g.reservePoint w)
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
      have t' := free_iff.mp t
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
    exact Bundle.hidden (muted_ok ih p e) avoid
  · contradiction

end Renju.Lower.Stream
