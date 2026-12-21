import Lower.Guards
namespace Renju.Lower

/-- The caller rules out an immediate Black win. After a legal Black move, White must win or
withstand the remaining Black turns. `finalTurn` handles the last move separately. -/
def Answer (k B W b : Nat) : Prop :=
  foul (B ||| bit b) W b = false →
    ∃ w, Vacant (B ||| bit b) W w ∧
      (whiteWin W w = true ∨ Holds k (B ||| bit b) (W ||| bit w))

def Explicit (k B W r b : Nat) (g : Guard) : Prop :=
  ∀ xs, Fits B W r g xs → Vacant (place B xs) W b → Answer k (place B xs) W b

def Universal (k B W r : Nat) (g : Guard) : Prop :=
  ∀ xs, Fits B W (r+1) g xs →
    ∃ w, Vacant (place B xs) W w ∧
      (whiteWin W w = true ∨ Holds k (place B xs) (W ||| bit w))

theorem reply {k B W r w : Nat} {g : Guard}
    (v : Vacant B W w) (rest : Covers k B (W ||| bit w) (r+1) g) :
    Universal k B W r (g.reservePoint w) := by
  intro xs h
  obtain ⟨vw,next⟩ := fitsWhite h v
  exact ⟨w,vw,Or.inr (rest xs next)⟩

theorem hiddenMove {k B W r b : Nat} {g : Guard}
    (h : Universal k B W r g) (hb : g.avoid.testBit b = false) :
    Explicit k B W r b g.pull := by
  intro xs f v _
  refine h (b::xs) ⟨by simp [f.size],?_,Guard.extend f.ok hb⟩
  exact List.forall_mem_cons.mpr ⟨(actualVacant v).1,f.free⟩

theorem explicitReply {k B W r b w : Nat} {g : Guard}
    (vw : Vacant (B ||| bit b) W w)
    (rest : whiteWin W w = true ∨ Covers k (B ||| bit b) (W ||| bit w) r g) :
    Explicit k B W r b (g.reservePoint w) := by
  intro xs h v _
  have f : Fits (B ||| bit b) W r (g.reservePoint w) xs := by
    refine ⟨h.size,?_,h.ok⟩
    intro u hu
    have hv := h.free u hu
    have ne : b ≠ u := fun e => (actualVacant v).2 (e.symm ▸ hu)
    exact ⟨hv.1,by simp [Nat.testBit_or,hv.2.1,ne],hv.2.2⟩
  obtain ⟨a,hf⟩ := fitsWhite f vw
  rw [← place_add]
  exact ⟨w,a,rest.imp_right fun z => z xs hf⟩

/-- An extra Black stone can change a foul verdict. Reserving every vacant point forces the
hidden list to be empty. -/
theorem explicitFoul {k B W r b : Nat}
    (bad : foul (B ||| bit b) W b = true) :
    Explicit k B W r b ⟨free B W,[]⟩ := by
  intro xs f _ legal
  cases xs with
  | nil => exact False.elim (Bool.false_ne_true (legal.symm.trans bad))
  | cons x xs =>
    have blocked := f.ok.1 x (by simp)
    have unblocked := free_iff.mpr (f.free x (by simp))
    exact False.elim (Bool.false_ne_true (blocked.symm.trans unblocked))

def NoFive (B W r : Nat) (g : Guard) : Prop :=
  ∀ xs, Fits B W r g xs → clear (place B xs) W = true

theorem finalTurn {B W r : Nat} {g : Guard} (safe : NoFive B W r g) :
    Covers 1 B W r g :=
  fun xs f => clearOne (safe xs f)

/-- Check each vacant point in `d.avoid` separately. The general branch covers all other
Black moves. -/
theorem splitBranches {k B W r : Nat} {g d : Guard}
    (safe : NoFive B W r g)
    (generic : Universal k B W r d)
    (single : ∀ b, Vacant B W b → d.avoid.testBit b = true → Explicit k B W r b g) :
    Covers (k+1) B W r (g.meet d.pull) := by
  intro xs f
  obtain ⟨ok,ok'⟩ := Guard.meet_iff.mp f.ok
  have base : Fits B W r g xs := ⟨f.size,f.free,ok⟩
  rw [Holds]
  intro b v
  refine ⟨noWin (safe xs base) b v, fun legal => Or.inr ?_⟩
  cases hb : d.avoid.testBit b with
  | false => exact hiddenMove generic hb xs ⟨f.size,f.free,ok'⟩ v legal
  | true => exact single b (actualVacant v).1 hb xs base v legal

theorem allExplicit {k B W r : Nat} {g : Guard}
    (safe : NoFive B W r g)
    (single : ∀ b, Vacant B W b → Explicit k B W r b g) : Covers (k+1) B W r g := by
  intro xs f
  rw [Holds]
  intro b v
  exact ⟨noWin (safe xs f) b v, fun legal => Or.inr (single b (actualVacant v).1 xs f v legal)⟩

theorem winElsewhere {k B W w b : Nat}
    (v : Vacant B W w) (win : whiteWin W w = true) (ne : b ≠ w) : Answer k B W b := by
  intro _
  exact ⟨w,⟨v.1,by simp [Nat.testBit_or,v.2.1,ne],v.2.2⟩,Or.inl win⟩

theorem uniqueWhite {k B W w : Nat}
    (safe : clear B W = true)
    (v : Vacant B W w) (win : whiteWin W w = true)
    (forced : Answer k B W w) : Holds (k+1) B W := by
  rw [Holds]
  intro b vb
  refine ⟨noWin safe b vb, fun legal => Or.inr ?_⟩
  by_cases e : b = w
  · subst b; exact forced legal
  · exact winElsewhere v win e legal

theorem twoWhite {k B W w z : Nat}
    (safe : clear B W = true)
    (v : Vacant B W w) (win : whiteWin W w = true)
    (vz : Vacant B W z) (winz : whiteWin W z = true)
    (ne : w ≠ z) : Holds (k+1) B W :=
  uniqueWhite safe v win (winElsewhere vz winz ne)

end Renju.Lower
