import Lower.BundleExtra

/-! Replay selected Black replies in the byte order of the certificate.
The state is a cursor and the intersection of all guards obtained so far. -/
namespace Renju.Lower.Bundle

@[inline] def dropFirst (m : Nat) : Nat := m &&& (m-1)
@[inline] def first (m : Nat) : Nat := (m ^^^ dropFirst m).log2

theorem dropFirst_iff (m i : Nat) :
    (dropFirst m).testBit i = true ↔
      m.testBit i = true ∧ ∃ j, j < i ∧ m.testBit j = true := by
  induction i generalizing m with
  | zero =>
    simp [dropFirst,Nat.testBit_zero]
    omega
  | succ i ih =>
    rw [dropFirst,Nat.testBit_and,Bool.and_eq_true]
    simp only [Nat.testBit_succ]
    by_cases odd : m % 2 = 1
    · rw [show (m-1)/2 = m/2 by omega]
      exact ⟨fun h => ⟨h.1,0,Nat.zero_lt_succ _,Nat.mod_two_eq_one_iff_testBit_zero.mp odd⟩,
             fun h => ⟨h.1,h.1⟩⟩
    · rw [show (m-1)/2 = m/2 - 1 by omega]
      have prev := ih (m/2)
      rw [dropFirst,Nat.testBit_and,Bool.and_eq_true] at prev
      rw [prev]
      constructor
      · rintro ⟨b,j,t,h⟩
        exact ⟨b,j+1,Nat.succ_lt_succ t,by rw [Nat.testBit_add_one,h]⟩
      · rintro ⟨b,j,t,h⟩
        cases j with
        | zero => exact False.elim (odd (Nat.mod_two_eq_one_iff_testBit_zero.mpr h))
        | succ j => exact ⟨b,j,Nat.lt_of_succ_lt_succ t,by rw [← Nat.testBit_succ,h]⟩

theorem first_spec {m : Nat} (nz : m ≠ 0) :
    m.testBit (first m) = true ∧ ∀ i, m.testBit i = true → first m ≤ i := by
  have nonempty : m ^^^ dropFirst m ≠ 0 := by
    intro eq
    have t := congrArg (fun a => m ^^^ a) eq
    simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at t
    have bound : dropFirst m ≤ m-1 := Nat.and_le_right
    omega
  have low : (without m (m-1)).testBit (first m) = true := Nat.testBit_log2 nonempty
  rw [without_test,Bool.and_eq_true,Bool.not_eq_true'] at low
  refine ⟨low.1,fun i hi => Nat.le_of_not_gt fun lt => ?_⟩
  have tail := (dropFirst_iff m (first m)).mpr ⟨low.1,i,lt,hi⟩
  simp [dropFirst,low.2] at tail

theorem after_first {m : Nat} (nz : m ≠ 0) (i : Nat) :
    (dropFirst m).testBit i = true ↔ m.testBit i = true ∧ first m < i := by
  obtain ⟨mem,least⟩ := first_spec nz
  rw [dropFirst_iff]
  constructor
  · rintro ⟨h,j,lt,t⟩
    exact ⟨h,Nat.lt_of_le_of_lt (least j t) lt⟩
  · exact fun h => ⟨h.1,_,h.2,mem⟩

abbrev VisitStep := Nat → Nat → Option (Nat × Bundle)

private def visitAux (step : VisitStep) : Nat → Nat → Nat → Bundle → Option (Nat × Bundle)
  | 0, m, c, g => if m == 0 then some (c,g) else none
  | n+1, m, c, g =>
    if m == 0 then some (c,g) else
    let tail := dropFirst m
    match step (m ^^^ tail).log2 c with
    | none => none
    | some (d,h) => visitAux step n tail d (g.meet h)

/-- The only indices sent to step are the set bits from 0 through 224. -/
@[inline] def visit (m : Nat) (step : VisitStep) (cursor : Nat) : Option (Nat × Bundle) :=
  visitAux step 225 (m &&& boardMask) cursor empty

/-- Trace specification. Each cursor is precisely the preceding step's output. -/
inductive Trace (step : VisitStep) : List Nat → Nat → Bundle → Nat → Bundle → Prop
  | nil (c : Nat) (g : Bundle) : Trace step [] c g c g
  | cons {b c d e : Nat} {g h t : Bundle} {bs : List Nat} :
      step b c = some (d,h) → Trace step bs d (g.meet h) e t →
      Trace step (b::bs) c g e t

private theorem visitAux_order {step : VisitStep} {n m c d : Nat} {a g : Bundle}
    (ok : visitAux step n m c a = some (d,g)) :
    ∃ bs : List Nat, bs.Pairwise (· < ·) ∧
      (∀ b, b ∈ bs ↔ m.testBit b = true) ∧ Trace step bs c a d g := by
  induction n generalizing m c a with
  | zero =>
    rw [visitAux] at ok
    split at ok
    · rename_i z
      have h := beq_iff_eq.mp z
      subst m
      cases ok
      exact ⟨[],by simp,by simp,.nil _ _⟩
    · contradiction
  | succ n ih =>
    by_cases nz : m = 0
    · subst m
      simp only [visitAux,beq_self_eq_true,ite_true] at ok
      cases ok
      exact ⟨[],by simp,by simp,.nil _ _⟩
    simp only [visitAux,beq_iff_eq,nz,ite_false] at ok
    change (match step (first m) c with
      | none => none
      | some (e,h) => visitAux step n (dropFirst m) e (a.meet h)) = some (d,g) at ok
    cases one : step (first m) c with
    | none => simp [one] at ok
    | some item =>
      obtain ⟨e,h⟩ := item
      rw [one] at ok
      obtain ⟨bs,ord,mem,tail⟩ := ih ok
      obtain ⟨hit,least⟩ := first_spec nz
      refine ⟨first m :: bs,List.pairwise_cons.mpr ⟨?_,ord⟩,?_,.cons one tail⟩
      · exact fun b hb => ((after_first nz b).mp ((mem b).mp hb)).2
      · intro b
        rw [List.mem_cons,mem,after_first nz]
        constructor
        · rintro (rfl|t)
          · exact hit
          · exact t.1
        · intro t
          rcases Nat.eq_or_lt_of_le (least b t) with e|l
          · exact Or.inl e.symm
          · exact Or.inr ⟨t,l⟩

theorem visit_order {step : VisitStep} {m c d : Nat} {g : Bundle}
    (ok : visit m step c = some (d,g)) :
    ∃ bs : List Nat, bs.Pairwise (· < ·) ∧
      (∀ b, b ∈ bs ↔ b < 225 ∧ m.testBit b = true) ∧ Trace step bs c empty d g := by
  obtain ⟨bs,ord,mem,trace⟩ := visitAux_order ok
  refine ⟨bs,ord,fun b => ?_,trace⟩
  rw [mem,Nat.testBit_and,boardMask,Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true,decide_eq_true_eq,and_comm]

theorem Trace.initial {step : VisitStep} {bs : List Nat} {c d : Nat} {a g : Bundle}
    (trace : Trace step bs c a d g) {xs : List Nat} (ok : g.accepts xs) :
    a.accepts xs := by
  induction trace with
  | nil => exact ok
  | cons _ _ ih => exact (meet_iff.mp (ih ok)).1

theorem Trace.step_at {step : VisitStep} {bs : List Nat} {c d b : Nat} {a g : Bundle}
    (trace : Trace step bs c a d g) (mem : b ∈ bs) :
    ∃ u v h, step b u = some (v,h) ∧ ∀ xs, g.accepts xs → h.accepts xs := by
  induction trace with
  | nil => simp at mem
  | cons one tail ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,_,_,one,fun _ ok => (meet_iff.mp (tail.initial ok)).2⟩
    · exact ih later

theorem visit_sound {step : VisitStep} {m c d : Nat} {g : Bundle}
    (ok : visit m step c = some (d,g)) {b : Nat} (hb : b < 225)
    (hm : m.testBit b = true) :
    ∃ u v h, step b u = some (v,h) ∧ ∀ xs, g.accepts xs → h.accepts xs := by
  obtain ⟨_,_,mem,trace⟩ := visit_order ok
  exact trace.step_at ((mem b).mpr ⟨hb,hm⟩)

theorem visit_fits {step : VisitStep} {m c d : Nat} {g : Bundle}
    (ok : visit m step c = some (d,g)) {b : Nat} (hb : b < 225)
    (hm : m.testBit b = true) {B W r : Nat} {xs : List Nat}
    (f : Fits B W r g.toGuard xs) :
    ∃ u v h, step b u = some (v,h) ∧ Fits B W r h.toGuard xs := by
  obtain ⟨u,v,h,single,accept⟩ := visit_sound ok hb hm
  exact ⟨u,v,h,single,f.size,f.free,accepts_iff.mpr (accept xs (accepts_iff.mp f.ok))⟩

theorem visit_explicit {step : VisitStep} {m c d : Nat} {g : Bundle}
    (ok : visit m step c = some (d,g)) {b k B W r : Nat} (hb : b < 225)
    (hm : m.testBit b = true)
    (one : ∀ u v h, step b u = some (v,h) → Explicit k B W r b h.toGuard) :
    Explicit k B W r b g.toGuard := by
  intro xs f
  obtain ⟨u,v,h,t,ok'⟩ := visit_fits ok hb hm f
  exact one u v h t xs ok'

end Renju.Lower.Bundle
