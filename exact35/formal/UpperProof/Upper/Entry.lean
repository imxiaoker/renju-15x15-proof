import Upper.Sound

/-! From verified books to all legal White openings, then the empty board.
This file contains no strategy data and uses no native evaluation. -/
namespace Renju

abbrev Choices := List (Nat × Nat)

def Accepted (xs : Choices) : Prop :=
  ∀ a ∈ xs, BW 33 .black center (bit a.2)

theorem accepted {xs : Choices} {data : ByteArray}
    (h : xs.all (fun a => check data a.1 a.2) = true) : Accepted xs :=
  fun a ha => check_sound ((List.all_eq_true.mp h) a ha)

def cells : Choices → Nat
  | [] => 0
  | x :: xs => bit x.2 ||| cells xs

def union : List Choices → Nat
  | [] => 0
  | xs :: xss => cells xs ||| union xss

theorem from_cells {w : Nat} {xs : Choices} (ok : Accepted xs)
    (hw : (cells xs).testBit w = true) : BW 33 .black center (bit w) := by
  induction xs with
  | nil => simp [cells] at hw
  | cons a xs ih =>
    simp only [cells,Nat.testBit_or,bit_test,Bool.or_eq_true,decide_eq_true_eq] at hw
    rcases hw with eq|other
    · rw [← eq]
      exact ok a (by simp)
    · exact ih (fun b hb => ok b (List.mem_cons_of_mem _ hb)) other

theorem from_union {w : Nat} {groups : List Choices}
    (ok : ∀ xs ∈ groups, Accepted xs)
    (hw : (union groups).testBit w = true) : BW 33 .black center (bit w) := by
  induction groups with
  | nil => simp [union] at hw
  | cons xs rest ih =>
    rw [union,Nat.testBit_or,Bool.or_eq_true] at hw
    rcases hw with here|later
    · exact from_cells (ok xs (by simp)) here
    · exact ih (fun ys hy => ok ys (List.mem_cons_of_mem _ hy)) later

set_option maxHeartbeats 0 in
private theorem initial_quiet : quiet center 0 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem initial_safe : foul center 0 112 = false := by decide +kernel

theorem reduce35 (groups : List Choices)
    (full : union groups = free center 0)
    (ok : ∀ xs ∈ groups, Accepted xs) : Upper35 := by
  unfold Upper35
  rw [BW]
  refine ⟨112, by unfold Vacant; decide, fun _ => rfl, Or.inr ⟨?_,?_⟩⟩
  · rw [Nat.zero_or]; exact initial_safe
  · rw [Nat.zero_or]
    change BW 34 .white center 0
    rw [BW]
    refine ⟨⟨0, by unfold Vacant; decide⟩, ?_⟩
    intro w hw
    have mem : (union groups).testBit w = true := by rw [full]; exact free_iff.mpr hw
    have notWhite := quiet_sound initial_quiet (V := 0) (Or.inl rfl) hw.2.1 (by simp)
    rw [Nat.zero_or]
    exact ⟨notWhite, from_union ok mem⟩

end Renju
