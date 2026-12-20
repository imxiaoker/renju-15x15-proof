import Lower.Symmetry
import Lower.Openings

/-!
H8 and H9 are fixed by reflection. Black 3 on the H file is its own
representative. White 4 need not be fixed then, so we retain *every*
Black 5 under each retained choice of Black 3.
-/
namespace Renju.Lower

def RepresentativeAfterSix (k : Nat) : Prop :=
  ∀ b, Vacant B2 W2 b → 7 ≤ b % 15 →
    ∀ e, Vacant (B4 b) (W4 b) e → Holds k (B6 b e) (W6 b e)

theorem mirrorB2 : Mirror B2 B2 := Mirror.single 112
theorem mirrorW2 : Mirror W2 W2 := Mirror.single 97

theorem mirrorB4 (b : Nat) : Mirror (B4 b) (B4 (reflect b)) := mirrorB2.place b

theorem widthB4 {b : Nat} (v : Vacant B2 W2 b) : B4 b < 2^225 :=
  Mirror.bounded (B := B2) (by decide) v.1

theorem representative_reflect {b : Nat} (l : b % 15 < 7) : 7 ≤ reflect b % 15 := by
  rw [reflect_col]
  omega

theorem representativeOfAfterSix {k : Nat} (h : AfterSix k) : RepresentativeAfterSix k :=
  fun b v _ => h b v

/-- The direct proof reflects the White strategy itself. Only the choices
stored for the representatives are used in it. -/
theorem representativeStrategy {k : Nat} (ok : opening = true)
    (h : RepresentativeAfterSix k) : Holds (k+2) B2 W2 := by
  unfold opening at ok
  rw [layer,Bool.and_eq_true,beq_iff_eq] at ok
  have row (b : Nat) (v : Vacant B2 W2 b) (r : 7 ≤ b % 15) :
      Vacant (B4 b) W2 (w4 b) ∧ Holds (k+1) (B4 b) (W4 b) := by
    have yes := every_sound ok.2 (free_iff.mpr v)
    rw [Bool.and_eq_true] at yes
    exact ⟨free_iff.mp yes.1,descend yes.2 (fun e ve _ => h b v r e ve)⟩
  rw [Holds]
  intro b vb
  refine ⟨by simp [ok.1],fun _ => Or.inr ?_⟩
  by_cases r : 7 ≤ b % 15
  · obtain ⟨legal,safe⟩ := row b vb r
    exact ⟨w4 b,legal,Or.inr safe⟩
  · have vr := (mirrorB2.vacant mirrorW2).mp vb
    obtain ⟨legal,safe⟩ := row _ vr (representative_reflect (Nat.lt_of_not_ge r))
    have m := (mirrorB4 b).symm
    exact ⟨_,(m.vacant mirrorW2).mp legal,Or.inr
      (m.holds (mirrorW2.place _) (widthB4 vr) (widthB4 vb) safe)⟩

theorem representativeOpenings {k : Nat} (h : RepresentativeAfterSix k) :
    Holds (k+2) B2 W2 :=
  representativeStrategy checkedOpening h

theorem lowerFromRepresentatives (h : RepresentativeAfterSix 14) {d : Nat} (hd : d < 35) :
    ¬ Game.WinWithin d .black 0 0 :=
  fromH9 (representativeOpenings h) hd

/-- Optional consistency test for the fully expanded White reply tables.
The direct proof above needs no equality between the stored replies on
opposite sides of the board. -/
def reflectionCheck : Bool :=
  every (free B2 W2) fun b =>
    if b % 15 < 7 then
      (w4 (reflect b) == reflect (w4 b)) &&
        every (free (B4 b) (W4 b)) fun e =>
          w6 (reflect b) (reflect e) == reflect (w6 b e)
    else true

theorem mirrorRow {b e : Nat} (ok : reflectionCheck = true)
    (vb : Vacant B2 W2 b) (l : b % 15 < 7) (ve : Vacant (B4 b) (W4 b) e) :
    Vacant (B4 (reflect b)) (W4 (reflect b)) (reflect e) ∧
    Mirror (B6 b e) (B6 (reflect b) (reflect e)) ∧
    Mirror (W6 b e) (W6 (reflect b) (reflect e)) := by
  unfold reflectionCheck at ok
  have entry := every_sound ok (free_iff.mpr vb)
  simp only [ite_eq_left l,Bool.and_eq_true,beq_iff_eq] at entry
  have h4 : Mirror (W4 b) (W4 (reflect b)) := by
    unfold W4
    rw [entry.1]
    exact mirrorW2.place _
  have h6 := every_sound entry.2 (free_iff.mpr ve)
  rw [beq_iff_eq] at h6
  refine ⟨((mirrorB4 b).vacant h4).mp ve,(mirrorB4 b).place e,?_⟩
  unfold W6
  rw [h6]
  exact h4.place _

/-- Transfer to the original all-positions statement for any verified
expansion of the two reply tables. -/
theorem afterSixOfRepresentatives {k : Nat} (ok : reflectionCheck = true)
    (h : RepresentativeAfterSix k) : AfterSix k := by
  intro b vb e ve
  by_cases r : 7 ≤ b % 15
  · exact h b vb r e ve
  have left := Nat.lt_of_not_ge r
  have vr := (mirrorB2.vacant mirrorW2).mp vb
  obtain ⟨er,black,white⟩ := mirrorRow ok vb left ve
  have width := Mirror.bounded (widthB4 vb) ve.1
  exact black.symm.holds white.symm (black.width width) width
    (h _ vr (representative_reflect left) _ er)

theorem afterSix_iff_representatives {k : Nat} (ok : reflectionCheck = true) :
    AfterSix k ↔ RepresentativeAfterSix k :=
  ⟨representativeOfAfterSix,afterSixOfRepresentatives ok⟩

end Renju.Lower
