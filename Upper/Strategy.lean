import Upper.Model

/-!
# A single strategy and complete games

Black can use a function of the two sets of stones alone. White may depend
on the whole history. A play ends exactly at Black's first exact five. Its
length counts real moves and is not obtained from the book metadata.
-/
namespace Renju.Game
open FoulSpec

abbrev Policy := Nat → Nat → Point
/-- White sees all earlier moves, most recent first, and both sets of stones. -/
abbrev Reply := List Point → Nat → Nat → Point

def Permitted (τ : Reply) : Prop :=
  ∀ hist B W, (∃ q, vacant B W q) → vacant B W (τ hist B W)

/-- A permitted reply function exists. Its choice on a full board is immaterial. -/
theorem permitted_exists : ∃ τ, Permitted τ := by
  have aux (B W : Nat) : ∃ q, (∃ r, vacant B W r) → vacant B W q := by
    by_cases has : ∃ r, vacant B W r
    · exact ⟨Classical.choose has, fun _ => Classical.choose_spec has⟩
    · exact ⟨(0,0), fun h => False.elim (has h)⟩
  exact ⟨fun _ B W => Classical.choose (aux B W),
    fun _ B W => Classical.choose_spec (aux B W)⟩

/-- A completed legal play, indexed by the exact number of moves. No
constructor permits a pass, a foul, continuing after a win or stopping
without an exact five. -/
inductive EndsInFive (σ : Policy) (τ : Reply) :
    List Point → Side → Nat → Nat → Nat → Prop where
  | five {h B W}
      (empty : vacant B W (σ B W))
      (first : B = 0 → σ B W = (7,7))
      (line : blackLine B (σ B W)) :
      EndsInFive σ τ h .black B W 1
  | black {h B W t}
      (empty : vacant B W (σ B W))
      (first : B = 0 → σ B W = (7,7))
      (noWin : ¬blackLine B (σ B W))
      (legal : ¬Foul (B ||| bit (idx (σ B W))) W (idx (σ B W)))
      (rest : EndsInFive σ τ (σ B W :: h) .white (B ||| bit (idx (σ B W))) W t) :
      EndsInFive σ τ h .black B W (t+1)
  | white {h B W t}
      (empty : vacant B W (τ h B W))
      (noWin : ¬whiteLine W (τ h B W))
      (rest : EndsInFive σ τ (τ h B W :: h) .black B (W ||| bit (idx (τ h B W))) t) :
      EndsInFive σ τ h .white B W (t+1)

private theorem least {P : Nat → Prop} (hex : ∃ n, P n) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  obtain ⟨n,hn⟩ := hex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ j, j < n ∧ P j
    · obtain ⟨j,lt,hj⟩ := e
      exact ih j lt hj
    · exact ⟨n,hn,fun j hj => Nat.le_of_not_lt fun lt => e ⟨j,lt,hj⟩⟩

private def Good (B W : Nat) (q : Point) (d : Nat) : Prop :=
  vacant B W q ∧ (B = 0 → q = (7,7)) ∧
    (blackLine B q ∨ (¬blackLine B q ∧
      ¬ Foul (B ||| bit (idx q)) W (idx q) ∧
      WinWithin d .white (B ||| bit (idx q)) W))

/-- On any winnable board choose a move for the least available budget.
Nothing about the history or remaining time is needed to break ties. -/
private theorem best (B W : Nat) :
    ∃ q, ∀ d, WinWithin (d+1) .black B W → ∃ m, m ≤ d ∧ Good B W q m := by
  by_cases e : ∃ m, WinWithin (m+1) .black B W
  · obtain ⟨m,win,lb⟩ := least e
    have ex : ∃ q, Good B W q m := by rw [WinWithin] at win; exact win
    obtain ⟨q,hq⟩ := ex
    exact ⟨q,fun d h => ⟨m, lb d h,hq⟩⟩
  · exact ⟨(0,0),fun d h => False.elim (e ⟨d,h⟩)⟩

private theorem play (σ : Policy) (τ : Reply)
    (ch : ∀ B W d, WinWithin (d+1) .black B W → ∃ m, m ≤ d ∧ Good B W (σ B W) m)
    (ok : Permitted τ) (d : Nat) (side : Side) (B W : Nat) (hist : List Point)
    (win : WinWithin d side B W) : ∃ t, t ≤ d ∧ EndsInFive σ τ hist side B W t := by
  induction d using Nat.strongRecOn generalizing side B W hist with
  | ind d ih =>
    cases d with
    | zero => simp [WinWithin] at win
    | succ d =>
      cases side with
      | black =>
        obtain ⟨m,hm,v,f,w⟩ := ch B W d win
        rcases w with w | ⟨nw,l,next⟩
        · exact ⟨1,by omega,.five v f w⟩
        · obtain ⟨t,ht,rest⟩ := ih m (by omega) .white _ _ (σ B W :: hist) next
          exact ⟨t+1,by omega,.black v f nw l rest⟩
      | white =>
        rw [WinWithin] at win
        have v := ok hist B W win.1
        obtain ⟨nw,next⟩ := win.2 _ v
        obtain ⟨t,ht,rest⟩ := ih d (by omega) .black _ _ (τ hist B W :: hist) next
        exact ⟨t+1,by omega,.white v nw rest⟩

theorem parity {σ τ hist side B W t} (g : EndsInFive σ τ hist side B W t) :
    t % 2 = (match side with | .black => 1 | .white => 0) := by
  induction g with
  | five => rfl
  | black _ _ _ _ _ ih => simp only at ih ⊢; omega
  | white _ _ _ ih => simp only at ih ⊢; omega

/-- This is uniform even across starting positions and ply budgets. -/
theorem uniform :
    ∃ σ : Policy, ∀ τ : Reply, Permitted τ → ∀ d B W hist,
      WinWithin d .black B W → ∃ t, t ≤ d ∧ t % 2 = 1 ∧ EndsInFive σ τ hist .black B W t := by
  let σ : Policy := fun B W => Classical.choose (best B W)
  refine ⟨σ,?_⟩
  intro τ ok d B W hist win
  obtain ⟨t,ht,r⟩ := play σ τ (fun b w => Classical.choose_spec (best b w))
    ok d .black B W hist win
  exact ⟨t, ht, parity r, r⟩

/-- The final ply is forced once both players have fixed their strategies. -/
theorem unique_length {σ τ hist side B W t u} (g : EndsInFive σ τ hist side B W t)
    (g' : EndsInFive σ τ hist side B W u) : t = u := by
  induction g generalizing u with
  | five _ _ line =>
    cases g' with
    | five => rfl
    | black _ _ noWin => exact False.elim (noWin line)
  | black _ _ noWin _ _ ih =>
    cases g' with
    | five _ _ line => exact False.elim (noWin line)
    | black _ _ _ _ rest => exact congrArg Nat.succ (ih rest)
  | white _ _ _ ih =>
    cases g' with
    | white _ _ rest => exact congrArg Nat.succ (ih rest)

theorem first_center {σ τ t} (g : EndsInFive σ τ [] .black 0 0 t) :
    σ 0 0 = (7,7) := by
  cases g with
  | five _ first => exact first rfl
  | black _ first => exact first rfl

/-- Specialize the strategy to the empty board and arbitrary history-based
White play. The center constraint also follows directly from the play rules. -/
theorem from_empty {d : Nat} (start : WinWithin d .black 0 0) :
    ∃ σ : Policy, σ 0 0 = (7,7) ∧ ∀ τ : Reply, Permitted τ →
      ∃ t, t ≤ d ∧ t % 2 = 1 ∧ EndsInFive σ τ [] .black 0 0 t := by
  obtain ⟨σ,good⟩ := uniform
  obtain ⟨τ,ok⟩ := permitted_exists
  obtain ⟨_,_,_,game⟩ := good τ ok d 0 0 [] start
  exact ⟨σ,first_center game,fun φ valid => good φ valid d 0 0 [] start⟩

end Renju.Game
