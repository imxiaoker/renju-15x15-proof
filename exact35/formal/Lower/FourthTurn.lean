import Lower.Attack
import Renju.Embed

namespace Renju.Lower

def hints : ByteArray := book% "data/forks.bin"

def forkAt (p : Nat) : Fork :=
  ⟨(hints[p]?.getD 255).toNat,(hints[p+1]?.getD 255).toNat,(hints[p+2]?.getD 255).toNat⟩

def fourthTurn (b e : Nat) : Bool :=
  let p := 6*(225*b+e)
  forkDefense (forkAt p) (forkAt (p+3)) threePlus (B6 b e) (W6 b e)

theorem fourthTurn_sound {b e : Nat} (h : fourthTurn b e = true) :
    Holds 4 (B6 b e) (W6 b e) :=
  forkDefense_sound threePlus_sound h

def partition (i : Nat) : Bool :=
  every (free B2 W2) fun b => b % 16 != i ||
    every (free (B4 b) (W4 b)) fun e => fourthTurn b e

theorem partition_sound (h : ∀ i, i < 16 → partition i = true) : AfterSix 4 := by
  intro b vb e ve
  have row := h (b%16) (Nat.mod_lt _ (by decide))
  unfold partition at row
  have hb := every_sound (x := b) row (free_iff.mpr vb)
  simp only [bne_self_eq_false,Bool.false_or] at hb
  have he := every_sound (x := e) hb (free_iff.mpr ve)
  exact fourthTurn_sound he

end Renju.Lower
