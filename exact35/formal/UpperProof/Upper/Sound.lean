import Upper.Spec
import Renju.Check
import Upper.Finish

/-!
# The link between the executable checker and the game

The induction hypothesis is quantified over physical boards. It does not
require that a given book address uniquely determine the stone sets. In
particular a compressed subgraph can be entered with different histories.
-/
namespace Renju

theorem free_iff {B W w : Nat} :
    (free B W).testBit w = true ↔ Vacant B W w := by
  unfold free boardMask
  rw [without_test, Nat.testBit_two_pow_sub_one]
  simp [Nat.testBit_or, Vacant]

theorem free_disjoint (B W : Nat) : free B W &&& W = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases t : (free B W).testBit i
  · rfl
  · exact (free_iff.mp t).2.2

theorem add_disjoint {B V b : Nat} (d : B &&& V = 0) (h : V.testBit b = false) :
    (B ||| bit b) &&& V = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have u := congrArg (fun n : Nat => n.testBit i) d
  by_cases hb : b = i
  · subst i; simp [h]
  · simpa [Nat.testBit_or, hb] using u

theorem white_add {B V w : Nat} (d : B &&& V = 0) (h : B.testBit w = false) :
    B &&& (V ||| bit w) = 0 := by
  rw [Nat.and_comm] at d ⊢
  exact add_disjoint d h

theorem Realizes.sub_left {W X V : Nat} (h : Realizes W X V) : sub W V := by
  rcases h with ⟨_,rfl⟩|⟨x,_,rfl⟩
  · exact fun _ t => t
  · intro i t; simp [Nat.testBit_or,t]

theorem Realizes.omit {W X V b : Nat} (h : Realizes W X V)
    (hW : W.testBit b = false) (hX : X.testBit b = false) : V.testBit b = false := by
  rcases h with ⟨_,rfl⟩|⟨x,hx,rfl⟩
  · exact hW
  · have n : x ≠ b := by intro e; subst x; simp [hx] at hX
    simp [Nat.testBit_or,hW,n]

theorem swap_stones (W x w : Nat) :
    W ||| bit x ||| bit w = W ||| bit w ||| bit x := by
  rw [Nat.or_assoc, Nat.or_comm (bit x), ← Nat.or_assoc]

/-- A certified step works for every compatible White placement, not merely
one representative. Its hypothesis notably does not include the move order,
the original book generator, or any trusted receipt. -/
def Supports (step : CheckStep) (d : Nat) : Prop :=
  ∀ p B W X, step p B W X = true → ∀ V, Realizes W X V →
    B ≠ 0 → B &&& V = 0 → BW d .black B V

theorem withRest_sound {Y x w : Nat} {f : Nat → Bool}
    (h : withRest Y x f = true) (hw : Y.testBit w = true) (ne : x ≠ w) :
    f (without Y (bit x)) = true := by
  have ok : (without Y (bit x)).testBit w = true := by simp [hw,ne]
  have nz : without Y (bit x) ≠ 0 := by intro e; simp [e] at ok
  simpa [withRest,nz] using h

theorem explicit_sound {step : CheckStep} {d p B W X V w : Nat}
    (ih : Supports step d) (h : explicitReply step p B W X w = true)
    (hv : Realizes W X V) (hn : B ≠ 0) (hd : B &&& V = 0) (vac : Vacant B V w) :
    BW d .black B (V ||| bit w) := by
  have disj := white_add hd vac.2.1
  rcases hv with ⟨rfl,rfl⟩|⟨x,hx,rfl⟩
  · exact ih p B (V ||| bit w) 0 (by simpa [explicitReply] using h) _
      (Or.inl ⟨rfl,rfl⟩) hn disj
  · have nz : X ≠ 0 := by intro e; simp [e] at hx
    have ne : w ≠ x := by
      intro e; subst w
      have bad := vac.2.2
      simp [Nat.testBit_or] at bad
    simp only [explicitReply, beq_iff_eq, nz, ite_false] at h
    have accepted := withRest_sound h hx ne
    exact ih _ _ _ _ accepted _ (Or.inr ⟨x,by simp [hx,ne],swap_stones W x w⟩) hn disj

theorem defaults_sound {step : CheckStep} {d p B W X V R w : Nat}
    (ih : Supports step (d+1)) (h : defaults step p B W X R = true)
    (hv : Realizes W X V) (hn : B ≠ 0) (hd : B &&& V = 0)
    (vac : Vacant B V w) (hw : R.testBit w = true) :
    BW (d+1) .black B (V ||| bit w) := by
  have nz : R ≠ 0 := by intro e; simp [e] at hw
  simp only [defaults, beq_iff_eq, nz, ite_false] at h
  split at h
  · have dd : (wins B &&& free B W) &&& W = 0 := by
      rw [Nat.and_assoc, free_disjoint, Nat.and_zero]
    obtain ⟨b, hb, hwb⟩ := finish_sound h hv dd hw
    rw [Nat.testBit_and, Bool.and_eq_true, free_iff] at hb
    rw [BW]
    exact ⟨b,⟨hb.2.1,hb.2.2.1,hwb⟩,fun eq => (hn eq).elim,Or.inl hb.1⟩
  · have disj := white_add hd vac.2.1
    rcases hv with ⟨rfl,rfl⟩|⟨x,hx,rfl⟩
    · simp only [ite_true] at h
      exact ih _ _ _ _ h _ (Or.inr ⟨w,hw,rfl⟩) hn disj
    · have nn : X ≠ 0 := by intro e; simp [e] at hx
      have ne : x ≠ w := by
        intro e; subst w
        have bad := vac.2.2
        simp [Nat.testBit_or] at bad
      simp only [nn, ite_false] at h
      have accepted := withRest_sound (every_sound h hx) hw ne
      exact ih _ _ _ _ accepted _ (Or.inr ⟨w,by simp [hw,ne],rfl⟩) hn disj

/-- Removing a checked exception cannot lose a different White reply.
The lemma also handles ignored, invalid and repeated exception indices. -/
theorem cover_sound {c : Book} {step : CheckStep} {d p B W X V w n q R : Nat}
    (ih : Supports step (d+1)) (h : cover c step p B W X n q R = true)
    (hv : Realizes W X V) (hn : B ≠ 0) (hd : B &&& V = 0)
    (vac : Vacant B V w) (hw : R.testBit w = true) :
    BW (d+1) .black B (V ||| bit w) := by
  induction n generalizing q R with
  | zero => exact defaults_sound ih (by simpa only [cover] using h) hv hn hd vac hw
  | succ n rec =>
    simp only [cover] at h
    split at h
    · rw [Bool.and_eq_true] at h
      by_cases eq : loc c q = w
      · rw [eq] at h
        exact explicit_sound ih h.1 hv hn hd vac
      · exact rec h.2 (by simp [Nat.testBit_xor, hw,eq])
    · exact rec h hw

/-- The budget decreases by two exactly when a Black and a White
stone have both been placed. Nothing about the DAG is axiomatized. -/
theorem visit_sound (c : Book) (n : Nat) : Supports (visit c n) (2*n+1) := by
  induction n with
  | zero =>
    intro p B W X h
    simp [visit] at h
  | succ n ih =>
    intro p B W X h V hv hn hd
    simp only [visit, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_or,
      Bool.or_eq_false_iff, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨bound,⟨⟨bb,bw⟩,bx⟩⟩,safeB⟩,quietB⟩,spare⟩,branches⟩ := h
    have bv := hv.omit bw bx
    let b := loc c p
    let T := B ||| bit b
    have nz : T ≠ 0 := by
      intro eq
      have : T.testBit b = true := by simp [T,Nat.testBit_or]
      simp [eq] at this
    have dj : T &&& V = 0 := add_disjoint hd bv
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega, BW]
    refine ⟨b,⟨bound,bb,bv⟩,fun eq => (hn eq).elim,
      Or.inr ⟨safe_sound safeB hv,?_⟩⟩
    rw [BW]
    constructor
    · obtain ⟨w,hw,wv⟩ := reserve_sound spare hv (free_disjoint T W)
      have vc := free_iff.mp hw
      exact ⟨w,vc.1,vc.2.1,wv⟩
    · intro w vac
      have hW : W.testBit w = false := by
        apply Bool.eq_false_iff.mpr
        intro hW
        exact Bool.false_ne_true (vac.2.2.symm.trans (hv.sub_left w hW))
      have wmem : (free T W).testBit w = true := free_iff.mpr ⟨vac.1,vac.2.1,hW⟩
      refine ⟨quiet_sound quietB (hv.imp_left And.right) vac.2.1 dj,?_⟩
      exact cover_sound ih branches hv nz dj vac wmem

theorem check_sound {data : ByteArray} {t w : Nat} (h : check data t w = true) :
    BW 33 .black center (bit w) := by
  simp only [check, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  have dj : center &&& bit w = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases eq : w = i
    · subst i; simp [center,Ne.symm h.1.2]
    · simp [eq]
  exact visit_sound _ 16 _ _ _ _ h.2 _ (Or.inl ⟨rfl,rfl⟩) (by decide) dj

end Renju
