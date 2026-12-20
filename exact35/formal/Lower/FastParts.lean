import Lower.Parts
import Lower.BundleWordsFinal
import Lower.StraightMasksSeed

namespace Renju.Lower.FastParts
open Seg hiding Position
open WordsFinal
open Leaves

theorem terminal {a : Position} {k : Nat} {l : List Goal} {g : Bundle}
    (h : Proved l) (seen : l.contains (k,a.B,a.W) = true) :
    Covers k a.B a.W 0 g.toGuard := by
  intro xs f
  have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero f.size)
  subst xs
  exact use h seen

def finish (a : Position) (r : Nat) (res : WordsFinal.Output) : WordsFinal.Output :=
  match res with
  | some (d,g) => some (d,if r == 0 then .empty else g.clip a.B a.W)
  | none => none

theorem finish_ok {res : WordsFinal.Output} {a : Position} {r d k : Nat} {g : Bundle}
    (h : finish a r res = some (d,g))
    (ih : ∀ e t, res = some (e,t) → Covers k a.B a.W r t.toGuard) :
    Covers k a.B a.W r g.toGuard := by
  unfold finish at h
  split at h
  · cases h
    have proof := ih _ _ rfl
    split
    · rename_i zero
      rw [beq_iff_eq] at zero
      subst r
      intro xs f
      have n := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero f.size)
      subst xs
      exact onBoard proof
    · exact Bundle.covers_clip_iff.mpr proof
  · cases h

/-- Byte 247 is an extension of the upstream format used only on the
boundary of a proved subtree with zero hidden Black stones. -/
def walk (data : ByteArray) (l : List Goal) : Nat → WordsFinal.Step
  | 0, _, _, c => some (c,.empty)
  | k+1, a, r, c =>
    if k >= 3 && r == 0 && WordsFinal.byte data c == 247 then
      if l.contains (k+1,a.B,a.W) then some (c+1,.empty) else none
    else
      let next := walk data l k
      let result :=
        if k >= 3 && r == 0 && WordsFinal.byte data c == 250 && !twoEmpty (winsForWhite a.q.top a.B a.W) then
          WordsFinal.oriented data next a k c
        else WordsFinal.node data next a k r c
      finish a r result

theorem sound {l : List Goal} (deps : Proved l) (data : ByteArray) (k : Nat) :
    WordsFinal.Sound (walk data l k) k := by
  induction k with
  | zero =>
    intro _ _ _ _ _ _ _ _ _
    exact trivial
  | succ k ih =>
    intro a r c d g p h
    rw [walk] at h
    split at h
    · rename_i cond
      simp only [Bool.and_eq_true,beq_iff_eq] at cond
      have eq : r = 0 := cond.1.2
      subst r
      split at h
      · rename_i hit
        exact terminal deps hit
      · cases h
    apply finish_ok h
    intro d' t res
    split at res
    · rename_i z
      simp only [Bool.and_eq_true,beq_iff_eq] at z
      have eq : r = 0 := z.1.1.2
      subst r
      exact WordsFinal.oriented_ok ih p res
    · exact WordsFinal.node_ok ih p res

def check (data : ByteArray) (l : List Goal) (q : Goal) (c stop : Nat) : Bool :=
  let (k,B,W) := q
  c <= stop && stop <= data.size && ample B W k &&
    match walk data l k (WordsFinal.Sparse.initial B W) 0 c with
    | some (d,_) => d == stop
    | none => false

theorem check_sound {data : ByteArray} {l : List Goal} {q : Goal} {c stop : Nat}
    (h : check data l q c stop = true) (deps : Proved l) : Defended q := by
  rcases q with ⟨k,B,W⟩
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨_,width⟩,read⟩ := h
  split at read
  · rename_i _ _ result
    exact onBoard (sound deps data k (WordsFinal.Sparse.initial_ok width) result)
  · cases read


def run (data : ByteArray) (j : Parts.Job) := check data j.deps j.goal j.first j.stop

theorem byData {data : ByteArray} {items : List Parts.Job}
    (h : items.all (run data) = true) : Parts.Checked items :=
  fun _ hj => check_sound (List.all_eq_true.mp h _ hj)

end Renju.Lower.FastParts
