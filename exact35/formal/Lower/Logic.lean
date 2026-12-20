import Upper.Model
import Upper.Strategy

/-!
A horizon counted in Black turns. No new game rules are introduced.
The empty-board condition is needed only when lifting past H8.
-/
namespace Renju.Lower
open Game

/-- At each legal Black continuation, White can survive k further Black turns.
The last Black move needs no subsequent White reply. -/
def Holds : Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | k+1, B, W =>
    ∀ b, Vacant B W b →
      (wins B).testBit b = false ∧
      (foul (B ||| bit b) W b = false →
        k = 0 ∨ ∃ w, Vacant (B ||| bit b) W w ∧
          (whiteWin W w = true ∨ Holds k (B ||| bit b) (W ||| bit w)))

/-- Budget 2k includes the final *White* turn. This proves the even as
well as the odd cutoff, without inferring a lower bound from a long line. -/
theorem reject {k B W : Nat} (h : Holds k B W) {d : Nat} (hd : d ≤ 2*k) :
    ¬ BW d .black B W := by
  induction k generalizing B W d with
  | zero =>
    have : d = 0 := by omega
    subst d
    simp [BW]
  | succ k ih =>
    intro win
    cases d with
    | zero => exact win
    | succ d =>
      rw [BW] at win
      obtain ⟨b,v,_,endNow|⟨legal,next⟩⟩ := win
      · exact Bool.false_ne_true ((h b v).1.symm.trans endNow)
      cases d with
      | zero => exact next
      | succ d =>
        rw [BW] at next
        rcases (h b v).2 legal with last | ⟨w,wv,resp⟩
        · obtain ⟨w,hw⟩ := next.1
          have z : d = 0 := by omega
          subst d
          exact (next.2 w hw).2
        obtain ⟨nw,rest⟩ := next.2 w wv
        rcases resp with finish | smaller
        · exact Bool.false_ne_true (nw.symm.trans finish)
        · exact ih smaller (by omega) rest

/-- One counter-opening suffices. H9 has index 97, H8 has index 112. -/
theorem fromOpening {k : Nat} (h : Holds k (bit 112) (bit 97)) {d : Nat} (hd : d ≤ 2*k+2) :
    ¬ WinWithin d .black 0 0 := by
  intro win
  have v := (bw_iff d .black 0 0 (by decide)).mpr win
  cases d with
  | zero => exact v
  | succ d =>
    rw [BW] at v
    obtain ⟨b,_,first,e⟩ := v
    have := first rfl
    subst b
    rcases e with immediate|⟨_,next⟩
    · have no : (wins 0).testBit 112 = false := by decide +kernel
      exact Bool.false_ne_true (no.symm.trans immediate)
    cases d with
    | zero => exact next
    | succ d =>
      rw [BW, Nat.zero_or] at next
      have response := (next.2 97 (by unfold Vacant; decide)).2
      rw [Nat.zero_or] at response
      exact reject h (by omega) response

theorem fromH9 (h : Holds 16 (bit 112) (bit 97)) {d : Nat} (hd : d < 35) :
    ¬ WinWithin d .black 0 0 :=
  fromOpening h (by omega)

/-- No successful play can require a larger budget than its bound. -/
theorem mono {d n : Nat} (le : d ≤ n) (s : Side) (B W : Nat) :
    WinWithin d s B W → WinWithin n s B W := by
  induction d generalizing n s B W with
  | zero => intro h; exact False.elim h
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases s with
      | black =>
        rw [WinWithin, WinWithin]
        rintro ⟨p,hv,hc,win|⟨nowin,legal,next⟩⟩
        · exact ⟨p,hv,hc,Or.inl win⟩
        · exact ⟨p,hv,hc,Or.inr ⟨nowin,legal,ih (by omega) _ _ _ next⟩⟩
      | white =>
        rw [WinWithin, WinWithin]
        intro w
        exact ⟨w.1,fun q hq => ⟨(w.2 q hq).1, ih (by omega) _ _ _ (w.2 q hq).2⟩⟩

theorem optimal (upper : WinWithin 35 .black 0 0)
    (h : Holds 16 (bit 112) (bit 97)) (d : Nat) :
    WinWithin d .black 0 0 ↔ 35 ≤ d := by
  constructor
  · intro win
    exact Nat.le_of_not_lt (fun lt => fromH9 h lt win)
  · intro le
    exact mono le _ _ _ upper

end Renju.Lower
