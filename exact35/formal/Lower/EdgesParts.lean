import Lower.DirectParts
import Lower.BundleWordsEdges

/-! Segmented replay uses the same job and dependency semantics as
DirectParts. Only the recursive step is replaced. -/
namespace Renju.Lower.EdgesParts
open Seg hiding Position
open WordsDirect (Position)
open Leaves


/-- Byte 247 is an extension of the upstream format used only on the
boundary of a proved subtree with zero hidden Black stones. -/
def walk (data : ByteArray) (l : List Goal) : Nat → WordsEdges.Step
  | 0, _, _, c => some (c,.empty)
  | k+1, a, r, c =>
    if k >= 3 && r == 0 && WordsEdges.byte data c == 247 then
      if l.contains (k+1,a.B,a.W) then some (c+1,.empty) else none
    else
      let next := walk data l k
      let result :=
        if k >= 3 && r == 0 && WordsEdges.byte data c == 250 && !WordsEdges.paired (WordsDirect.quickWhite a.q a.B a.W) then
          WordsEdges.oriented data next a k c
        else WordsEdges.node data next a k r c
      DirectParts.finish a r result

theorem sound {l : List Goal} (deps : Proved l) (data : ByteArray) (k : Nat) :
    WordsEdges.Sound (walk data l k) k := by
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
        exact DirectParts.terminal deps hit
      · cases h
    apply DirectParts.finish_ok h
    intro d' t res
    split at res
    · rename_i z
      simp only [Bool.and_eq_true,beq_iff_eq] at z
      have eq : r = 0 := z.1.1.2
      subst r
      exact WordsEdges.oriented_ok ih p res
    · exact WordsEdges.node_ok ih p res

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


def run (data : ByteArray) (j : Parts.Job) := check data j.deps j.goal j.first j.stop

theorem byData {data : ByteArray} {items : List Parts.Job}
    (h : items.all (run data) = true) : Parts.Checked items :=
  fun _ hj => check_sound (List.all_eq_true.mp h _ hj)

end Renju.Lower.EdgesParts
