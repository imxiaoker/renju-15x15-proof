import Lower.Reader
namespace Renju.Lower.Rows

abbrev Key := Nat × Nat
abbrev Row := Key × ByteArray

def valid (x : Key) : Bool :=
  (free B2 W2).testBit x.1 &&
    (free (B4 x.1) (W4 x.1)).testBit x.2

def run (r : Row) : Bool :=
  valid r.1 &&
  Reader.walk r.2 14 (Reader.offset r.2 (r.2.size-4))
    (B6 r.1.1 r.1.2) (W6 r.1.1 r.1.2)

def Solved (x : Key) : Prop :=
  Vacant B2 W2 x.1 ∧ Vacant (B4 x.1) (W4 x.1) x.2 ∧
  Holds 14 (B6 x.1 x.2) (W6 x.1 x.2)

def AllSolved (l : List Key) : Prop := ∀ x ∈ l, Solved x

theorem run_sound (r : Row) (h : run r = true) : Solved r.1 := by
  simp only [run,valid,Bool.and_eq_true] at h
  exact ⟨free_iff.mp h.1.1,free_iff.mp h.1.2,Reader.sound _ 14 _ _ _ h.2⟩

theorem all_sound {l : List Row} (h : l.all run = true) : AllSolved (l.map Prod.fst) := by
  intro x hx
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hx
  exact run_sound r (List.all_eq_true.mp h _ mem)

theorem append {l r : List Key} (a : AllSolved l) (b : AllSolved r) :
    AllSolved (l ++ r) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (a x) (b x)

theorem remaining {l : List Key} (complete : AllSolved l)
    (todo : ∀ b, Vacant B2 W2 b → ∀ e, Vacant (B4 b) (W4 b) e →
      (b,e) ∉ l → Holds 14 (B6 b e) (W6 b e)) :
    AfterSix 14 := by
  intro b vb e ve
  by_cases h : (b,e) ∈ l
  · exact (complete _ h).2.2
  exact todo b vb e ve h

end Renju.Lower.Rows
