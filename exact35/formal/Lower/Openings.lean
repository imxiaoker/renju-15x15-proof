import Lower.Logic
import Upper.Sound
import Renju.Embed

/-!
Check White's replies at plies 4 and 6 for every vacant Black choice at plies 3 and 5.
The reflection argument is in `SymmetryOpenings`.
-/
namespace Renju.Lower

def table4 : ByteArray := book% "data/W4.bin"
def table6 : ByteArray := book% "data/W6.bin"

def w4 (b : Nat) : Nat := (table4[b]?.getD 255).toNat
def w6 (b e : Nat) : Nat := (table6[b*225+e]?.getD 255).toNat
def B2 : Nat := bit 112
def W2 : Nat := bit 97
def B4 (b : Nat) := B2 ||| bit b
def W4 (b : Nat) := W2 ||| bit (w4 b)
def B6 (b e : Nat) := B4 b ||| bit e
def W6 (b e : Nat) := W4 b ||| bit (w6 b e)

def layer (B W : Nat) (reply : Nat → Nat) (next : Nat → Bool) : Bool :=
  wins B == 0 && every (free B W) fun b =>
    (free (B ||| bit b) W).testBit (reply b) && next b

def opening : Bool :=
  layer B2 W2 w4 fun b =>
    layer (B4 b) (W4 b) (w6 b) fun e => wins (B6 b e) == 0

theorem checkedOpening : opening = true := by native_decide

theorem descend {B W k : Nat} {reply : Nat → Nat} {next : Nat → Bool}
    (ok : layer B W reply next = true)
    (follow : ∀ b, Vacant B W b → next b = true →
      Holds k (B ||| bit b) (W ||| bit (reply b))) : Holds (k+1) B W := by
  rw [layer,Bool.and_eq_true,beq_iff_eq] at ok
  rw [Holds]
  intro b v
  have g := every_sound ok.2 (free_iff.mpr v)
  rw [Bool.and_eq_true] at g
  exact ⟨by simp [ok.1],fun _ => Or.inr
    ⟨reply b, free_iff.mp g.1, Or.inr (follow b v g.2)⟩⟩

def AfterSix (k : Nat) := ∀ b, Vacant B2 W2 b →
  ∀ e, Vacant (B4 b) (W4 b) e → Holds k (B6 b e) (W6 b e)

theorem openings {k : Nat} (h : AfterSix k) :
    Holds (k+2) (bit 112) (bit 97) := by
  apply descend checkedOpening
  intro b vb row
  apply descend row
  intro e ve _
  exact h b vb e ve

theorem lastMove {B W : Nat} (h : wins B = 0) : Holds 1 B W := by
  rw [Holds]
  intro b _
  exact ⟨by simp [h],fun _ => Or.inl rfl⟩

/-- The opening tables alone show that White can survive Black's moves at plies 3, 5 and 7. -/
theorem throughSeven : Holds 3 B2 W2 := by
  apply descend checkedOpening
  intro b _ row
  apply descend row
  intro e _ quiet
  exact lastMove (beq_iff_eq.mp quiet)

theorem lowerFromSix (h : AfterSix 14) {d : Nat} (hd : d < 35) :
    ¬ Game.WinWithin d .black 0 0 :=
  fromH9 (openings h) hd

end Renju.Lower
