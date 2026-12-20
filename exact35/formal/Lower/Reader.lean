import Lower.Three

/-! Advice is untrusted. Every branch in this evaluator uses the actual
stones from the current history, even if the same address is entered with
different stones. A misdirected or cyclic pointer cannot extend the horizon. -/
namespace Renju.Lower.Reader

abbrev Step := Nat → Nat → Nat → Bool

@[inline] def code (data : ByteArray) (p : Nat) : Nat := (data[p]?.getD 255).toNat
@[inline] def offset (data : ByteArray) (p : Nat) : Nat :=
  code data p + 256 * code data (p+1) + 65536 * code data (p+2) + 16777216 * code data (p+3)

/-- Search a short table of exceptional moves. Advice is never trusted:
a malformed index can only change the move or continuation we try. -/
def lookup (data : ByteArray) (base fallback b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => fallback
  | fuel+1, lo, hi =>
    if lo >= hi then fallback else
    let i := (lo+hi)/2
    let q := base+6*i
    let x := code data q
    if b == x then q+1 else if b < x then lookup data base fallback b fuel lo i
    else lookup data base fallback b fuel (i+1) hi

@[inline] def entry (data : ByteArray) (p b : Nat) : Nat :=
  if code data p == 4 then lookup data (p+7) (p+1) b 8 0 (code data (p+6))
  else p+1+5*b

def response (data : ByteArray) (step : Step) (k p B W b : Nat) : Bool :=
  let w := code data p
  if w == 254 then foul (B ||| bit b) W b
  else if w == 253 then k == 1 && singleCheck B W b
  else
    let B' := B ||| bit b
    (free B' W).testBit w && step (offset data (p+1)) B' (W ||| bit w)

def threat (B W w : Nat) := (free B W).testBit w && whiteWin W w

/-- Use the reply to the highest vacant point as an optional hint.
We check all premises on the current board. Outside the certified region,
the advice must justify every single vacant point as before. -/
def grouped (data : ByteArray) (p B W : Nat) : Nat :=
  let row := entry data p (free B W).log2
  let target := offset data (row+1)
  if code data target == 1 then
    (Fork.mk (code data row) (code data (target+1)) (code data (target+2))).acceptedRegion B W
  else 0

theorem grouped_sound {data : ByteArray} {p B W b k : Nat}
    (v : Vacant B W b) (h : (grouped data p B W).testBit b = true) :
    Answer (k+1) B W b := by
  simp only [grouped] at h
  split at h
  · exact Fork.covers v h
  · simp at h

def shared (data : ByteArray) (k p B W : Nat) : Nat :=
  let row := entry data p (free B W).log2
  if k == 2 && code data (offset data (row+1)) == 0 then
    Three.group B W (code data row)
  else grouped data p B W

theorem shared_sound {data : ByteArray} {k p B W b : Nat} (hk : (k == 0) ≠ true)
    (v : Vacant B W b) (h : (shared data k p B W).testBit b = true) :
    Answer k B W b := by
  simp only [shared] at h
  split at h
  · rename_i test
    rw [Bool.and_eq_true] at test
    have eq : k = 2 := beq_iff_eq.mp test.1
    subst k
    exact Three.group_sound h
  · cases k with
    | zero => exact False.elim (hk rfl)
    | succ k => exact grouped_sound v h

def walk (data : ByteArray) : Nat → Step
  | 0, _, _, _ => true
  | k+1, p, B, W =>
    let tag := code data p
    if k == 0 then clear B W
    else if tag == 0 then k == 1 && pairMask B W
    else
      clear B W &&
      (if tag == 1 then
        let u := code data (p+1)
        let v := code data (p+2)
        u != v && threat B W u && threat B W v
      else if tag == 2 then
        let w := code data (p+1)
        threat B W w && response data (walk data k) k (p+2) B W w
      else (tag == 3 || tag == 4) && every (without (free B W) (shared data k p B W)) fun b =>
        response data (walk data k) k (entry data p b) B W b)

theorem response_sound {data : ByteArray} {step : Step} {k p B W b : Nat}
    (ih : ∀ q S T, step q S T = true → Holds k S T)
    (h : response data step k p B W b = true) : Answer k B W b := by
  intro legal
  unfold response at h
  dsimp only at h
  split at h
  · exact False.elim (Bool.false_ne_true (legal.symm.trans h))
  split at h
  · rw [Bool.and_eq_true] at h
    have eq : k = 1 := beq_iff_eq.mp h.1
    subst k
    have ok := h.2
    simp only [singleCheck,legal,Bool.or_false] at ok
    obtain ⟨w,v,t⟩ := blockOne_sound ok
    exact ⟨w,v,Or.inr t⟩
  · rw [Bool.and_eq_true] at h
    exact ⟨_,free_iff.mp h.1,Or.inr (ih _ _ _ h.2)⟩

theorem threat_sound {B W w : Nat} (h : threat B W w = true) :
    Vacant B W w ∧ whiteWin W w = true := by
  rw [threat,Bool.and_eq_true] at h
  exact ⟨free_iff.mp h.1,h.2⟩

set_option maxHeartbeats 800000 in
theorem sound (data : ByteArray) (k : Nat) :
    ∀ p B W, walk data k p B W = true → Holds k B W := by
  induction k with
  | zero => intro _ _ _ _; exact trivial
  | succ k ih =>
    intro p B W h
    rw [walk] at h
    dsimp only at h
    split at h
    · rename_i e
      have : k = 0 := beq_iff_eq.mp e
      subst k
      exact clearOne h
    rename_i hk
    split at h
    · rw [Bool.and_eq_true] at h
      have : k = 1 := beq_iff_eq.mp h.1
      subst k
      exact pairMask_sound h.2
    rw [Bool.and_eq_true] at h
    obtain ⟨safe,h⟩ := h
    split at h
    · simp only [Bool.and_eq_true,bne_iff_ne] at h
      obtain ⟨v,t⟩ := threat_sound h.1.2
      obtain ⟨v',t'⟩ := threat_sound h.2
      exact twoWhite safe v t v' t' h.1.1
    split at h
    · rw [Bool.and_eq_true] at h
      obtain ⟨v,t⟩ := threat_sound h.1
      exact uniqueWhite safe v t (response_sound ih h.2)
    rw [Bool.and_eq_true] at h
    rw [Holds]
    intro b v
    cases grp : (shared data k p B W).testBit b with
    | true =>
      exact ⟨noWin safe b v,fun legal => Or.inr (shared_sound hk v grp legal)⟩
    | false =>
      have mem : (without (free B W) (shared data k p B W)).testBit b = true := by
        simp [free_iff.mpr v,grp]
      have row := every_sound (x := b) h.2 mem
      have ans := response_sound (b := b) (B := B) (W := W) (data := data)
        (p := entry data p b) ih row
      exact ⟨noWin safe b v,fun legal => Or.inr (ans legal)⟩

end Renju.Lower.Reader
