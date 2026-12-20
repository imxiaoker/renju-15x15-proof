import Lower.Rows

namespace Renju.Lower
open Rows

/-- Enumerate physical third and fifth move pairs. Each ply-four choice is
fixed by the same data used to construct the upper-level strategy. -/
def allKeys : List Key :=
  (List.range 225).flatMap fun b =>
    ((List.range 225).filter fun e => valid (b,e)).map fun e => (b,e)

theorem inKeys {b e : Nat} :
    (b,e) ∈ allKeys ↔ Vacant B2 W2 b ∧ Vacant (B4 b) (W4 b) e := by
  constructor
  · intro h
    obtain ⟨x,_,rest⟩ := List.mem_flatMap.mp h
    obtain ⟨y,m,he⟩ := List.mem_map.mp rest
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    have z := (List.mem_filter.mp m).2
    simp only [valid,Bool.and_eq_true] at z
    exact ⟨free_iff.mp z.1,free_iff.mp z.2⟩
  · rintro ⟨v,w⟩
    have ok : valid (b,e) = true := by simp [valid,free_iff.mpr v,free_iff.mpr w]
    exact List.mem_flatMap.mpr ⟨b,List.mem_range.mpr v.1,
      List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨List.mem_range.mpr w.1,ok⟩,rfl⟩⟩

def leftAfter (doneKeys : List Key) : List Key := allKeys.filter fun x => !doneKeys.contains x

theorem leftAfter_iff {doneKeys : List Key} {b e : Nat} : (b,e) ∈ leftAfter doneKeys ↔
    Vacant B2 W2 b ∧ Vacant (B4 b) (W4 b) e ∧ (b,e) ∉ doneKeys := by
  simp only [leftAfter,List.mem_filter,inKeys,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,List.contains_iff_mem,and_assoc]

end Renju.Lower
