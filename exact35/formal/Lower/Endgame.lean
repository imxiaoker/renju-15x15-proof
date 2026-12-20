import Lower.Openings

/-! Short endgames. The fast path gives Black an additional stone on any
vacant square and even counts overlines as threats. The other path tests
each possible attack on the actual board. -/
namespace Renju.Lower

def clear (B W : Nat) : Bool := (wins B &&& free B W) == 0

theorem noWin {B W : Nat} (h : clear B W = true) (b : Nat)
    (v : Vacant B W b) : (wins B).testBit b = false := by
  have m : wins B &&& free B W = 0 := beq_iff_eq.mp h
  have eq := congrArg (fun n : Nat => n.testBit b) m
  simpa [Nat.testBit_and,free_iff.mpr v] using eq

theorem clearOne {B W : Nat} (h : clear B W = true) : Holds 1 B W := by
  rw [Holds]
  exact fun b v => ⟨noWin h b v, fun _ => Or.inl rfl⟩

theorem exactImpliesFive {B b : Nat} (e : (wins B).testBit b = true) :
    whiteWin B b = true := by
  obtain ⟨_, a, p, hex⟩ := (Geometry.wins_iff _ _).mp e
  exact (Geometry.whiteWin_iff _ _).mpr ⟨a,p,hex.1⟩

def twoEmpty (s : Nat) : Bool := s != 0 && (s ^^^ bit s.log2) != 0

theorem otherEmpty {B W : Nat} (h : twoEmpty (free B W) = true) (b : Nat) :
    ∃ w, Vacant (B ||| bit b) W w := by
  have ok : reserve (free B W) (bit b) = true := by
    simp only [twoEmpty,Bool.and_eq_true] at h
    simp [reserve,h.1,h.2]
  obtain ⟨w,m,n⟩ := reserve_sound (V := bit b) (W := 0) ok
    (Or.inr ⟨b,by simp,by simp⟩) (Nat.and_zero _)
  obtain ⟨lt,eb,ew⟩ := free_iff.mp m
  exact ⟨w,lt,by rw [Nat.testBit_or,eb,n]; rfl,ew⟩

def fastPair (B W : Nat) : Bool :=
  W &&& B == 0 && twoEmpty (free B W) && quiet W B (free B W)

theorem fastPair_sound {B W : Nat} (h : fastPair B W = true)
    (now : clear B W = true) : Holds 2 B W := by
  simp only [fastPair,Bool.and_eq_true,beq_iff_eq] at h
  rw [Holds]
  intro b vb
  obtain ⟨w, vw⟩ := otherEmpty h.1.2 b
  refine ⟨noWin now b vb, fun _ => Or.inr ⟨w,vw, Or.inr ?_⟩⟩
  rw [Holds]
  intro p vp
  refine ⟨?_,fun _ => Or.inl rfl⟩
  have ew : W.testBit p = false := by
    have := vp.2.2
    simp only [Nat.testBit_or,Bool.or_eq_false_iff] at this
    exact this.1
  have sep : W &&& (B ||| bit b) = 0 := white_add h.1.1 vb.2.2
  have no := quiet_sound h.2 (Or.inr ⟨b,free_iff.mpr vb,rfl⟩) ew sep
  apply Bool.eq_false_iff.mpr
  exact fun eq => Bool.false_ne_true (no.symm.trans (exactImpliesFive eq))

def blockOne (B W : Nat) : Bool :=
  let F := free B W
  let T := wins B &&& F
  let w := if T == 0 then F.log2 else T.log2
  F.testBit w && (without T (bit w) == 0)

theorem blockOne_sound {B W : Nat} (h : blockOne B W = true) :
    ∃ w, Vacant B W w ∧ Holds 1 B (W ||| bit w) := by
  unfold blockOne at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  have he := beq_iff_eq.mp h.2
  refine ⟨_,free_iff.mp h.1, clearOne ?_⟩
  unfold clear
  rw [beq_iff_eq]
  refine Eq.trans ?_ he
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [free,without_test,Nat.testBit_or,Nat.testBit_and,Bool.not_or]
  simp [Bool.and_assoc]

def pair (B W : Nat) : Bool :=
  clear B W && (fastPair B W || every (free B W) fun b =>
    let B' := B ||| bit b
    blockOne B' W || foul B' W b)

theorem pair_sound {B W : Nat} (h : pair B W = true) : Holds 2 B W := by
  rw [pair,Bool.and_eq_true,Bool.or_eq_true] at h
  rcases h with ⟨now,short|long⟩
  · exact fastPair_sound short now
  rw [Holds]
  intro b vb
  refine ⟨noWin now b vb, fun legal => Or.inr ?_⟩
  have ok := every_sound long (free_iff.mpr vb)
  simp only [legal,Bool.or_false] at ok
  obtain ⟨w,vw,c⟩ := blockOne_sound ok
  exact ⟨w,vw,Or.inr c⟩

end Renju.Lower
