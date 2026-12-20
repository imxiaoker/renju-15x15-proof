import Lower.Logic
/-! The White player sees the full history. One choice function at each
horizon works against every Black policy, including illegal policies whose
plays never satisfy EndsInFive. -/
namespace Renju.Lower
open Game

def Safe (n B W : Nat) (q : Point) : Prop :=
  ¬ whiteLine W q ∧ WinWithin n .black B (W ||| bit (idx q))

def TestReply (n B W : Nat) (q : Point) : Prop :=
  ((∃ r, vacant B W r) → vacant B W q) ∧
  (Safe n B W q → ∀ r, vacant B W r → Safe n B W r)

theorem testExists (n B W : Nat) : ∃ q, TestReply n B W q := by
  classical
  by_cases h : ∃ r, vacant B W r ∧ ¬ Safe n B W r
  · obtain ⟨q,v,bad⟩ := h
    exact ⟨q,fun _ => v,fun good => False.elim (bad good)⟩
  obtain ⟨τ,ok⟩ := permitted_exists
  refine ⟨τ [] B W,ok [] B W,fun _ r hr => ?_⟩
  apply Classical.byContradiction
  intro fail
  exact h ⟨r,hr,fail⟩

noncomputable def testReply (d : Nat) : Reply :=
  fun hist B W => Classical.choose (testExists (d - (hist.length + 1)) B W)

theorem permitted_test (d : Nat) : Permitted (testReply d) :=
  fun hist B W => (Classical.choose_spec (testExists (d - (hist.length + 1)) B W)).1

theorem replayImpliesWin {σ : Policy} {d t B W : Nat} {hist : List Point} {s : Side}
    (g : EndsInFive σ (testReply d) hist s B W t) (enough : hist.length + t ≤ d) :
    WinWithin (d - hist.length) s B W := by
  induction g with
  | @five h b w empty first line =>
    have eq : d - h.length = (d - (h.length + 1)) + 1 := by omega
    rw [eq,WinWithin]
    exact ⟨_,empty,first,Or.inl line⟩
  | @black h b w t empty first noWin legal _ ih =>
    have eq : d - h.length = (d - (h.length + 1)) + 1 := by omega
    rw [eq,WinWithin]
    exact ⟨_,empty,first,Or.inr ⟨noWin,legal,ih (by simp only [List.length_cons]; omega)⟩⟩
  | @white h b w t empty noWin _ ih =>
    have eq : d - h.length = (d - (h.length + 1)) + 1 := by omega
    rw [eq,WinWithin]
    refine ⟨⟨_,empty⟩,?_⟩
    exact (Classical.choose_spec (testExists (d - (h.length + 1)) b w)).2
      ⟨noWin,ih (by simp only [List.length_cons]; omega)⟩

def Guaranteed (d : Nat) : Prop :=
  ∃ σ : Policy, σ 0 0 = (7,7) ∧ ∀ τ : Reply, Permitted τ →
    ∃ t, t ≤ d ∧ t % 2 = 1 ∧ EndsInFive σ τ [] .black 0 0 t

theorem guarantee_iff (d : Nat) : Guaranteed d ↔ WinWithin d .black 0 0 := by
  refine ⟨?_,from_empty⟩
  rintro ⟨σ,_,against⟩
  obtain ⟨t,le,_,g⟩ := against (testReply d) (permitted_test d)
  simpa using replayImpliesWin g (by simpa using le)

theorem singleDefense {d : Nat} (lose : ¬ WinWithin d .black 0 0) :
    ∃ τ : Reply, Permitted τ ∧ ∀ σ : Policy, ∀ t, t ≤ d →
      ¬ EndsInFive σ τ [] .black 0 0 t := by
  refine ⟨testReply d,permitted_test d,fun σ t le g => lose ?_⟩
  simpa using replayImpliesWin g (by simpa using le)

end Renju.Lower
