import Lower.SymmetryD4
import Lower.SymmetryRows

/-!
Different opening histories may reach the same pair of stone sets, possibly
in different orientations. The source of a certificate may therefore be
chosen by size or availability. Only the computed boards enter the proof.
The set of signatures stores both full bitboards. Hashes only index the set.
-/
namespace Renju.Lower.D4
open Rows

abbrev Position := Nat × Nat

private def improve (B W : Nat) (prev : Position) (t : Nat) : Position :=
  let black := reorient t B
  let white := reorient t W
  if black < prev.1 ∨ (black = prev.1 ∧ white < prev.2) then (black,white) else prev

def canonical (B W : Nat) : Position :=
  if B < 2^225 ∧ W < 2^225 then
    (List.range 8).foldl (improve B W) (B,W)
  else (B,W)

private theorem fold_preserves {k B W : Nat} (hb : B < 2^225) (hw : W < 2^225)
    (l : List Nat) (prev : Position) (ih : Holds k B W ↔ Holds k prev.1 prev.2) :
    Holds k B W ↔ Holds k (l.foldl (improve B W) prev).1
      (l.foldl (improve B W) prev).2 := by
  induction l generalizing prev with
  | nil => exact ih
  | cons t ts h =>
    rw [List.foldl_cons]
    apply h
    unfold improve
    dsimp only
    split
    · exact holds_iff t hb hw
    · exact ih

theorem canonical_iff (k B W : Nat) :
    Holds k B W ↔ Holds k (canonical B W).1 (canonical B W).2 := by
  unfold canonical
  split
  · rename_i h
    exact fold_preserves h.1 h.2 _ _ Iff.rfl
  · exact Iff.rfl

def signature (x : Key) : Position := canonical (B6 x.1 x.2) (W6 x.1 x.2)

theorem transfer {x y : Key} {k : Nat} (same : signature x = signature y)
    (proved : Holds k (B6 y.1 y.2) (W6 y.1 y.2)) :
    Holds k (B6 x.1 x.2) (W6 x.1 x.2) := by
  apply (canonical_iff ..).mpr
  unfold signature at same
  rw [same]
  exact (canonical_iff ..).mp proved

def signatures (l : List Key) : Std.HashSet Position :=
  Std.HashSet.ofList (l.map signature)

theorem lookup_iff {x : Key} {l : List Key} :
    (signatures l).contains (signature x) = true ↔
      ∃ y ∈ l, signature y = signature x := by
  rw [Std.HashSet.contains_iff_mem,signatures,Std.HashSet.mem_ofList,
    List.contains_iff_mem,List.mem_map]

def uncovered (selected : List Key) : List Key :=
  let known := signatures selected
  representativeKeys.filter fun x => !(known.contains (signature x))

def complete (selected : List Key) : Bool :=
  let known := signatures selected
  representativeKeys.all fun x => known.contains (signature x)

theorem complete_iff {selected : List Key} :
    complete selected = true ↔ uncovered selected = [] := by
  simp only [complete,uncovered,List.all_eq_true,List.filter_eq_nil_iff,
    Bool.not_eq_true',Bool.not_eq_false]

def Verified (k : Nat) (l : List Key) : Prop :=
  ∀ x ∈ l, Holds k (B6 x.1 x.2) (W6 x.1 x.2)

theorem ofRows {checked : List Key} (h : AllSolved checked) : Verified 14 checked :=
  fun x hx => (h x hx).2.2

theorem covered {k : Nat} {l : List Key} (h : Verified k l) {x : Key}
    (ok : (signatures l).contains (signature x) = true) :
    Holds k (B6 x.1 x.2) (W6 x.1 x.2) := by
  obtain ⟨y,mem,same⟩ := lookup_iff.mp ok
  exact transfer same.symm (h y mem)

/-- The concrete opening pairs justified by a partial collection.
This query ranges over both sides of the board. -/
def expanded (l : List Key) : List Key :=
  let known := signatures l
  allKeys.filter fun x => known.contains (signature x)

theorem expanded_verified {k : Nat} {l : List Key} (h : Verified k l) :
    Verified k (expanded l) :=
  fun _ hx => covered h (List.mem_filter.mp hx).2

theorem expanded_rows {l : List Key} (h : Verified 14 l) : AllSolved (expanded l) := by
  rintro ⟨b,e⟩ hx
  obtain ⟨vb,ve⟩ := inKeys.mp (List.mem_filter.mp hx).1
  exact ⟨vb,ve,expanded_verified h _ hx⟩

theorem representatives {k : Nat} {selected : List Key} (h : Verified k selected)
    (ok : complete selected = true) : RepresentativeAfterSix k := by
  intro b vb r e ve
  have hx := representativeKeys_iff.mpr ⟨vb,r,ve⟩
  exact covered h (x := (b,e)) (List.all_eq_true.mp ok _ hx)

theorem afterPartial {k : Nat} {selected : List Key} (h : Verified k selected)
    (rest : Verified k (uncovered selected)) : RepresentativeAfterSix k := by
  intro b vb r e ve
  have hx := representativeKeys_iff.mpr ⟨vb,r,ve⟩
  cases found : (signatures selected).contains (signature (b,e)) with
  | true => exact covered h found
  | false => exact rest (b,e) (List.mem_filter.mpr ⟨hx,by simp [found]⟩)

theorem append {k : Nat} {xs ys : List Key} (a : Verified k xs) (b : Verified k ys) :
    Verified k (xs ++ ys) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (a x) (b x)

theorem lowerFromCover {selected : List Key} (h : Verified 14 selected)
    (ok : complete selected = true) {d : Nat} (hd : d < 35) :
    ¬ Game.WinWithin d .black 0 0 := lowerFromRepresentatives (representatives h ok) hd

/-- A compact list of pairs of point indices. Coverage and checked rows
are the only facts used about its contents. -/
def decodeKeys (data : ByteArray) : List Key :=
  (List.range (data.size/2)).map fun j =>
    ((data[2*j]?.getD 255).toNat,(data[2*j+1]?.getD 255).toNat)

end Renju.Lower.D4
