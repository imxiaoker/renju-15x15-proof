import Lower.H35

/-! A cut is a lemma about a particular board. Only the full state is
compared. No identifier, digest or offset can authorize a cut. -/
namespace Renju.Lower.Leaves
open Seg

abbrev Goal := Nat × Nat × Nat
def Defended (q : Goal) := Holds q.1 q.2.1 q.2.2
def Proved (l : List Goal) : Prop := ∀ x ∈ l, Defended x

theorem nil : Proved [] := by simp [Proved]

theorem cons {q : Goal} {l : List Goal} (h : Defended q) (tail : Proved l) :
    Proved (q::l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|t
  · exact h
  · exact tail _ t

theorem append {a b : List Goal} (x : Proved a) (y : Proved b) :
    Proved (a ++ b) :=
  fun _ e => (List.mem_append.mp e).elim (x _) (y _)

theorem use {l : List Goal} {q : Goal} (h : Proved l) (seen : l.contains q = true) :
    Defended q := h q (List.contains_iff_mem.mp seen)

theorem apply_one {xs ys : List Goal} (h : Proved xs)
    (covered : ys.all (fun y => xs.contains y) = true) : Proved ys :=
  fun _ hy => use h (List.all_eq_true.mp covered _ hy)

theorem terminal {a : Position} {k : Nat} {l : List Goal} {g : Bundle}
    (h : Proved l) (seen : l.contains (k,a.B,a.W) = true) :
    Covers k a.B a.W 0 g.toGuard := by
  intro xs f
  have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero f.size)
  subst xs
  exact use h seen

def finish (a : Position) (r : Nat) (res : Stream.Output) : Stream.Output :=
  match res with
  | some (d,g) => some (d,if r == 0 then .empty else g.clip a.B a.W)
  | none => none

theorem finish_ok {res : Stream.Output} {a : Position} {r d k : Nat} {g : Bundle}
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
def walk (data : ByteArray) (l : List Goal) : Nat → Stream.Step
  | 0, _, _, c => some (c,.empty)
  | k+1, a, r, c =>
    if k >= 3 && r == 0 && Stream.byte data c == 247 then
      if l.contains (k+1,a.B,a.W) then some (c+1,.empty) else none
    else
      let next := walk data l k
      let result :=
        if k >= 3 && r == 0 && Stream.byte data c == 250 && !twoEmpty (winsForWhite a.q a.B a.W) then
          Stream.oriented data next a k c
        else Stream.node data next a k r c
      finish a r result

theorem sound {l : List Goal} (deps : Proved l) (data : ByteArray) (k : Nat) :
    Stream.Sound (walk data l k) k := by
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
      exact Stream.oriented_ok ih p res
    · exact Stream.node_ok ih p res

def check (data : ByteArray) (l : List Goal) (q : Goal) (c stop : Nat) : Bool :=
  let (k,B,W) := q
  c <= stop && stop <= data.size && ample B W k &&
    match walk data l k (Position.initial B W) 0 c with
    | some (d,_) => d == stop
    | none => false

theorem check_sound {data : ByteArray} {l : List Goal} {q : Goal} {c stop : Nat}
    (h : check data l q c stop = true) (deps : Proved l) : Defended q := by
  rcases q with ⟨k,B,W⟩
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨_,width⟩,read⟩ := h
  split at read
  · rename_i _ _ result
    exact onBoard (sound deps data k (Position.initial_ok width) result)
  · cases read

def target (b e : Nat) : Goal := (14,B6 b e,W6 b e)
theorem at_six {b e : Nat} (result : Defended (target b e)) :
    Holds 14 (B6 b e) (W6 b e) := result

end Renju.Lower.Leaves
