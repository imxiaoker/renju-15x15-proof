import Lower.Reader
import Lower.Eleven
import Lower.Thirteen
import Lower.Strategies

namespace Renju.Lower

/-- Individual entries supply move advice, not axioms or trusted success flags. -/
structure Advice where
  data : ByteArray
  start : Nat

def Accepted (b e : Nat) (a : Advice) : Bool :=
  Reader.walk a.data 14 a.start (B6 b e) (W6 b e)

def Complete (book : Nat → Nat → Advice) : Prop :=
  ∀ b, Vacant B2 W2 b → ∀ e, Vacant (B4 b) (W4 b) e →
    Accepted b e (book b e) = true

theorem discharge {book : Nat → Nat → Advice} (h : Complete book) : AfterSix 14 := by
  intro b vb e ve
  exact Reader.sound _ 14 _ _ _ (h b vb e ve)

theorem lowerOfBook {book : Nat → Nat → Advice}
    (h : Complete book) (d : Nat) (hd : d < 35) : ¬ Guaranteed d :=
  fun win => lowerFromSix (discharge h) hd ((guarantee_iff d).mp win)

theorem sharpOfBook (upper : Game.WinWithin 35 .black 0 0)
    {book : Nat → Nat → Advice} (h : Complete book) (d : Nat) :
    Guaranteed d ↔ 35 ≤ d :=
  (guarantee_iff d).trans (optimal upper (openings (discharge h)) d)

theorem throughTen : ∃ τ : Game.Reply, Game.Permitted τ ∧
    ∀ σ : Game.Policy, ∀ t, t ≤ 10 → ¬ Game.EndsInFive σ τ [] .black 0 0 t :=
  singleDefense (lowerEleven (by decide))

theorem throughFourteen : ∃ τ : Game.Reply, Game.Permitted τ ∧
    ∀ σ : Game.Policy, ∀ t, t ≤ 14 → ¬ Game.EndsInFive σ τ [] .black 0 0 t :=
  singleDefense (lowerFifteen (by decide))

end Renju.Lower
