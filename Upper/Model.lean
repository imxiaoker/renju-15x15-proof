import Upper.Spec
import Upper.FoulSpec

/-!
# Rules in board coordinates

A second presentation of the game with points in Fin 15 × Fin 15,
coordinate segments, sets of occurrences and the recursive, propositional
foul rule. The equivalence to BW is independent of all book computations.
-/
namespace Renju.Game
open FoulSpec
abbrev Point := Fin 15 × Fin 15

/-- Row from the top, then column from the left. -/
def idx (q : Point) : Nat := 15 * q.1.val + q.2.val
def vacant (B W : Nat) (q : Point) : Prop :=
  ¬ stones B (idx q) ∧ ¬ stones W (idx q)

def blackLine (B : Nat) (q : Point) : Prop :=
  ∃ a p, Geometry.Exact (B ||| bit (idx q)) (idx q) a p

def whiteLine (W : Nat) (q : Point) : Prop :=
  ∃ a p, Geometry.Five (W ||| bit (idx q)) (idx q) a p

/-- A game won by Black before the given ply budget is exhausted.
White may play on every vacant point and wins also with an overline.
Black wins on an exact five, and otherwise must not play a forbidden move.
A board with no available move is never an automatic win for Black. -/
def WinWithin : Nat → Side → Nat → Nat → Prop
  | 0, _, _, _ => False
  | n+1, .black, B, W =>
    ∃ q : Point, vacant B W q ∧ (B = 0 → q = (7,7)) ∧
      (blackLine B q ∨ (¬blackLine B q ∧
       ¬ Foul (B ||| bit (idx q)) W (idx q) ∧
       WinWithin n .white (B ||| bit (idx q)) W))
  | n+1, .white, B, W =>
    (∃ q : Point, vacant B W q) ∧
    ∀ q : Point, vacant B W q →
      ¬whiteLine W q ∧ WinWithin n .black B (W ||| bit (idx q))

theorem idx_lt (q : Point) : idx q < 225 := by
  unfold idx
  omega

theorem idx_center (q : Point) : idx q = 112 ↔ q = (7,7) := by
  constructor
  · intro h
    unfold idx at h
    apply Prod.ext
    · apply Fin.ext
      change q.1.val = 7
      omega
    · apply Fin.ext
      change q.2.val = 7
      omega
  · rintro rfl; rfl

theorem points (i : Nat) (h : i < 225) : ∃ q : Point, idx q = i :=
  ⟨(⟨i/15,by omega⟩,⟨i%15,by omega⟩),by
    change 15 * (i/15) + i%15 = i
    omega⟩

theorem free_point (B W : Nat) (q : Point) :
    Vacant B W (idx q) ↔ vacant B W q := by
  simp [Vacant, vacant, stones, idx_lt]

private theorem some_point (P : Nat → Prop) (B W : Nat) :
    (∃ i, Vacant B W i ∧ P i) ↔ (∃ q : Point, vacant B W q ∧ P (idx q)) := by
  constructor
  · rintro ⟨i,hi,t⟩
    obtain ⟨q,rfl⟩ := points i hi.1
    exact ⟨q, (free_point B W q).mp hi,t⟩
  · rintro ⟨q,hq,t⟩
    exact ⟨_, (free_point B W q).mpr hq,t⟩

private theorem each_point (P : Nat → Prop) (B W : Nat) :
    (∀ i, Vacant B W i → P i) ↔ (∀ q : Point, vacant B W q → P (idx q)) := by
  constructor
  · intro h q hv
    exact h _ ((free_point B W q).mpr hv)
  · intro h i hi
    obtain ⟨q,rfl⟩ := points i hi.1
    exact h q ((free_point B W q).mp hi)

private theorem width (B : Nat) (hB : B < 2^225) (q : Point) :
    B ||| bit (idx q) < 2^225 :=
  Nat.or_lt_two_pow hB (by
    rw [bit, Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by decide) (idx_lt q))

theorem bw_iff (d : Nat) (side : Side) (B W : Nat) (hB : B < 2^225) :
    BW d side B W ↔ WinWithin d side B W := by
  induction d generalizing side B W with
  | zero => exact Iff.rfl
  | succ d ih =>
    cases side with
    | black =>
      rw [BW, WinWithin, some_point]
      apply exists_congr
      intro q
      apply and_congr_right
      intro v
      have f := (free_point B W q).mpr v
      have bound := width B hB q
      rw [idx_center, Geometry.wins_iff, f.2.1,
        legal_iff _ _ _ bound (idx_lt q), ih .white _ W bound]
      unfold blackLine
      simp only [true_and]
      by_cases line : ∃ a p, Geometry.Exact (B ||| bit (idx q)) (idx q) a p <;> simp [line]
    | white =>
      rw [BW, WinWithin, each_point]
      apply and_congr
      · simpa using some_point (fun _ => True) B W
      · apply forall_congr'
        intro q
        apply imp_congr_right
        intro _
        rw [ih .black _ _ hB, ← Bool.not_eq_true, Geometry.whiteWin_iff]
        rfl

end Renju.Game
