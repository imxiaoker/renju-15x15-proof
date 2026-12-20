import Lower.Windows

namespace Renju.Lower.Three

/-- White needs one more vacant point after the two Black moves. -/
def space (B W : Nat) : Bool :=
  let i := (free B W).log2
  (free B W).testBit i && twoEmpty (free (B ||| bit i) W)

theorem space_sound {B W : Nat} (h : space B W = true) (b c : Nat) :
    ∃ w, Vacant (B ||| bit b ||| bit c) W w := by
  simp only [space,Bool.and_eq_true] at h
  let i := (free B W).log2
  by_cases hb : b = i
  · subst b; exact otherEmpty h.2 c
  by_cases hc : c = i
  · subst c; rw [swap_stones]; exact otherEmpty h.2 b
  exact ⟨i,Fork.putOther (Fork.putOther (free_iff.mp h.1) hb) hc⟩

def shield (B W : Nat) : Prop :=
  ∃ q : Nat, ∀ y, Vacant B W y → (wins B).testBit y = true → y = q

theorem shieldOfBlock {B W : Nat} (h : blockOne B W = true) : shield B W := by
  obtain ⟨q,v,ok⟩ := blockOne_sound h
  refine ⟨q,?_⟩
  intro y vy e
  by_cases r : y = q
  · exact r
  have turn : Vacant B (W ||| bit q) y :=
    ⟨vy.1,vy.2.1,by simp [Nat.testBit_or,vy.2.2,Ne.symm r]⟩
  exact False.elim (Bool.false_ne_true ((ok y turn).1.symm.trans e))

/-- There is no reliance on a foul at the intermediate position. In
particular, a Black move classified as a foul here may be legal with b added. -/
def ready (B W : Nat) : Bool :=
  W &&& B == 0 && space B W && quiet W B (without (free B W) (suspects B W)) &&
    every (free B W &&& suspects B W) (fun c => blockOne (B ||| bit c) W)

theorem ready_sound {B W c : Nat} (h : ready B W = true) (v : Vacant B W c) :
    shield (B ||| bit c) W := by
  simp only [ready,Bool.and_eq_true,beq_iff_eq] at h
  cases e : (suspects B W).testBit c with
  | true =>
    have mem : (free B W &&& suspects B W).testBit c = true := by
      simp [Nat.testBit_and,free_iff.mpr v,e]
    have check := every_sound (x := c) h.2 mem
    exact shieldOfBlock check
  | false =>
    have mem : (without (free B W) (suspects B W)).testBit c = true := by
      simp [free_iff.mpr v,e]
    have safe := Fork.clearAfter h.1.2 h.1.1.1 mem v.2.2
    exact ⟨0,fun y vy win => False.elim (Bool.false_ne_true ((noWin safe y vy).symm.trans win))⟩

theorem inheritWin {B W b c y : Nat} (sep : W &&& B = 0)
    (v : Vacant B W b) (vc : Vacant (B ||| bit b) W c)
    (out : (Windows.zone B W).testBit b = false)
    (vy : Vacant (B ||| bit b ||| bit c) W y)
    (e : (wins (B ||| bit b ||| bit c)).testBit y = true) :
    Vacant (B ||| bit c) W y ∧ (wins (B ||| bit c)).testBit y = true := by
  have d := white_add (white_add (white_add sep v.2.2) vc.2.2) vy.2.2
  have empty := vy.2.1
  simp only [Nat.testBit_or,Bool.or_eq_false_iff] at empty
  have em : (B ||| bit c).testBit y = false := by
    simp [Nat.testBit_or,empty.1.1,show c ≠ y from fun r => by
      have t := empty.2; simp [r] at t]
  obtain ⟨_,a,p,z⟩ := (Geometry.wins_iff _ _).mp e
  exact ⟨⟨vy.1,em,vy.2.2⟩,(Geometry.wins_iff _ _).mpr ⟨em,a,p,Windows.remove out d z⟩⟩

theorem shieldAfter {B W b c : Nat} (h : ready B W = true)
    (v : Vacant B W b) (vc : Vacant (B ||| bit b) W c)
    (out : (Windows.zone B W).testBit b = false) :
    ∃ w, Vacant (B ||| bit b ||| bit c) W w ∧ Holds 1 (B ||| bit b ||| bit c) (W ||| bit w) := by
  have z := vc.2.1
  rw [Nat.testBit_or,Bool.or_eq_false_iff] at z
  obtain ⟨q,protect⟩ := ready_sound h (show Vacant B W c from ⟨vc.1,z.1,vc.2.2⟩)
  simp only [ready,Bool.and_eq_true,beq_iff_eq] at h
  have choose : ∃ w, Vacant (B ||| bit b ||| bit c) W w ∧
      (Vacant (B ||| bit b ||| bit c) W q → w = q) := by
    by_cases freeQ : Vacant (B ||| bit b ||| bit c) W q
    · exact ⟨q,freeQ,fun _ => rfl⟩
    obtain ⟨w,vw⟩ := space_sound h.1.1.2 b c
    exact ⟨w,vw,fun bad => False.elim (freeQ bad)⟩
  obtain ⟨w,vw,hw⟩ := choose
  refine ⟨w,vw,?_⟩
  rw [Holds]
  intro y vy
  refine ⟨Bool.eq_false_iff.mpr ?_,fun _ => Or.inl rfl⟩
  intro win
  have ew := vy.2.2
  rw [Nat.testBit_or,Bool.or_eq_false_iff] at ew
  have prior : Vacant (B ||| bit b ||| bit c) W y := ⟨vy.1,vy.2.1,ew.1⟩
  obtain ⟨legal,old⟩ := inheritWin h.1.1.1 v vc out prior win
  have yq := protect y legal old
  subst q
  have eq := hw prior
  simpa [eq] using ew.2

def region (B W : Nat) : Nat :=
  if ready B W then without (free B W) (Windows.zone B W ||| suspects B W) else 0

theorem region_sound {B W b : Nat} (h : (region B W).testBit b = true) :
    Holds 2 (B ||| bit b) W := by
  unfold region at h
  split at h
  · rename_i rd
    simp only [without_test,Nat.testBit_or,Bool.and_eq_true,Bool.not_eq_true',
      Bool.or_eq_false_iff] at h
    have v := free_iff.mp h.1
    have direct := rd
    simp only [ready,Bool.and_eq_true,beq_iff_eq] at direct
    have m : (without (free B W) (suspects B W)).testBit b = true := by
      simp [h.1,h.2.2]
    have no := Fork.clearAfter direct.1.2 direct.1.1.1 m v.2.2
    rw [Holds]
    intro c vc
    obtain ⟨w,vw,next⟩ := shieldAfter rd v vc h.2.1
    exact ⟨noWin no c vc,fun _ => Or.inr ⟨w,vw,Or.inr next⟩⟩
  · simp at h

/-- The response may be chosen before seeing Black's move only on the
certified region. All other legal Black moves must still be examined. -/
def group (B W w : Nat) : Nat :=
  if (free B W).testBit w then region B (W ||| bit w) else 0

theorem group_sound {B W b w : Nat} (h : (group B W w).testBit b = true) :
    Answer 2 B W b := by
  unfold group at h
  split at h
  · rename_i hv
    have ok := region_sound h
    have ne : b ≠ w := by
      unfold region at h
      split at h
      · rw [without_test,Bool.and_eq_true] at h
        have empty := (free_iff.mp h.1).2.2
        intro e; simp [e,Nat.testBit_or] at empty
      · simp at h
    exact fun _ => ⟨w,Fork.putOther (free_iff.mp hv) ne,Or.inr ok⟩
  · simp at h

end Renju.Lower.Three
