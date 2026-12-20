import Lower.BundleWordsLanes
import Lower.BundleWordsBlocked

/-! At rank zero every accepted list of hidden stones is empty. The
explicit-branch scan therefore keeps only the cursor and discards guards.
As in Bundle.visit, each step removes the least remaining bit. -/
namespace Renju.Lower.WordsZero
open Seg hiding Position
open WordsDirect (Position)
abbrev Output := WordsDirect.Output
abbrev Step := WordsDirect.Step
abbrev Sound := WordsDirect.Sound
abbrev byte := WordsDirect.byte

private def one (data : ByteArray) (step : Step) (a : Position) (b c : Nat) : Option Nat :=
  let w := byte data c
  if w == 254 then
    if foul (a.B ||| bit b) a.W b then some (c+1) else none
  else if WordsSwift.legalReply a b w then
    match step (a.nextMove b w) 0 (c+1) with
    | some (d,_) => some d
    | none => none
  else none

private theorem one_ok {data : ByteArray} {step : Step} {a : Position} {k b c d : Nat}
    (ih : Sound step k) (p : a.Good (k+1) 0) (v : Vacant a.B a.W b)
    (ok : one data step a b c = some d) :
    ∃ h : Bundle, Explicit k a.B a.W 0 b h.toGuard := by
  suffices checked : ∃ g, WordsLanes.single data step a 0 b c = some (d,g) by
    obtain ⟨g,hit⟩ := checked
    rw [WordsLanes.single_eq] at hit
    exact ⟨g,WordsSwift.single_ok ih p v hit⟩
  unfold one at ok
  unfold WordsLanes.single
  dsimp only at ok ⊢
  split at ok
  · rename_i tag
    rw [ite_eq_left tag]
    split at ok
    · rename_i bad
      cases ok
      exact ⟨_,ite_eq_left bad⟩
    contradiction
  rename_i notBad
  rw [ite_eq_right notBad]
  split at ok
  · rename_i hit
    rw [ite_eq_left hit]
    split at ok
    · rename_i next g good
      cases ok
      rw [good]
      exact ⟨_,rfl⟩
    contradiction
  contradiction

@[specialize] private def scan (read : Nat → Nat → Option Nat) : Nat → Nat → Nat → Option Nat
  | 0, m, c => if m == 0 then some c else none
  | n+1, m, c =>
    if m == 0 then some c else
    let tail := Bundle.dropFirst m
    match read (m ^^^ tail).log2 c with
    | some d => scan read n tail d
    | none => none

private theorem visited {read : Nat → Nat → Option Nat} {n m c d b : Nat}
    (ok : scan read n m c = some d) (hit : m.testBit b = true) :
    ∃ i j, read b i = some j := by
  have nz : m ≠ 0 := by intro h; simp [h] at hit
  induction n generalizing m c with
  | zero => simp [scan,nz] at ok
  | succ n ih =>
    simp only [scan,beq_iff_eq,nz,ite_false] at ok
    split at ok
    · rename_i j step
      obtain ⟨_,lo⟩ := Bundle.first_spec nz
      rcases Nat.eq_or_lt_of_le (lo b hit) with e|lt
      · subst b; exact ⟨c,j,step⟩
      have h := (Bundle.after_first nz b).mpr ⟨hit,lt⟩
      exact ih ok h (by intro z; simp [z] at h)
    contradiction

def batch (data : ByteArray) (step : Step) (a : Position) (c m : Nat) : Output :=
  match scan (one data step a) 225 m c with
  | some d => some (d,.empty)
  | none => none

private theorem batch_ok {data : ByteArray} {step : Step} {a : Position} {k c d m : Nat}
    {g t : Bundle} (ih : Sound step k) (p : a.Good (k+1) 0)
    (safe : NoFive a.B a.W 0 g.toGuard)
    (others : ∀ b, Vacant a.B a.W b → m.testBit b = false →
      ∃ h : Bundle, Explicit k a.B a.W 0 b h.toGuard)
    (result : batch data step a c m = some (d,t)) :
    Covers (k+1) a.B a.W 0 t.toGuard := by
  unfold batch at result
  split at result
  · rename_i d' read
    have nil {xs : List Nat} (f : Fits a.B a.W 0 t.toGuard xs) (h : Bundle) :
        Fits a.B a.W 0 h.toGuard xs := by
      have eq := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero f.size)
      subst xs
      exact ⟨f.size,f.free,Bundle.accepts_iff.mpr (Bundle.accepts_nil _)⟩
    apply allExplicit
    · intro xs f
      exact safe xs (nil f g)
    intro b v xs f
    have answer : ∃ h : Bundle, Explicit k a.B a.W 0 b h.toGuard := by
      cases e : m.testBit b with
      | false => exact others b v e
      | true =>
        obtain ⟨u,j,hit⟩ := visited read e
        exact one_ok ih p v hit
    obtain ⟨h,proof⟩ := answer
    exact proof xs (nil f h)
  contradiction

def ordinary (data : ByteArray) (step : Step) (a : Position) (k r c : Nat) (g : Bundle) : Output :=
  let tag := byte data c
  if r == 0 && tag == 252 && k >= 2 && k <= 4 then
    batch data step a (c+1) (WordsDirect.Unanswered.explicitMask a.p a.q a.B a.W a.m)
  else if r == 0 && k >= 2 && tag < 225 then
    match WordsLanes.muted data step a 0 c with
    | some (d,h) => batch data step a d (h.avoid &&& free a.B a.W)
    | none => none
  else WordsLanes.ordinary data step a k r c g

theorem ordinary_ok {data : ByteArray} {step : Step} {a : Position} {k r c d : Nat}
    {g t : Bundle} (ih : Sound step k) (p : a.Good (k+1) r)
    (base : Filters.immediate a.p.view a.m.view = true) (safe : NoFive a.B a.W r g.toGuard)
    (res : ordinary data step a k r c g = some (d,t)) : Covers (k+1) a.B a.W r t.toGuard := by
  unfold ordinary at res
  dsimp only at res
  split at res
  · rename_i z
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at z
    have hz : r = 0 := z.1.1.1
    have ge : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) z.1.2
    subst r
    rw [WordsDirect.Unanswered.explicit_eq p.white] at res
    apply batch_ok ih p safe _ res
    intro b v miss
    exact ⟨_,Filters.spoilers_sound p.black p.white p.masks p.width ge base b v miss⟩
  split at res
  · rename_i z
    simp only [Bool.and_eq_true,beq_iff_eq] at z
    have hz : r = 0 := z.1.1
    subst r
    split at res
    · rename_i d' h read
      apply batch_ok ih p safe _ res
      intro b v out
      have avoid : h.avoid.testBit b = false := by simpa [Nat.testBit_and,free_iff.mpr v] using out
      rw [WordsLanes.muted_eq] at read
      exact ⟨h.pull,Bundle.hidden (WordsDirect.muted_ok ih p read) avoid⟩
    contradiction
  rw [WordsLanes.ordinary_eq _ _ _ _ _ _ _ p] at res
  exact WordsSwift.ordinary_ok ih p base safe res

end Renju.Lower.WordsZero
