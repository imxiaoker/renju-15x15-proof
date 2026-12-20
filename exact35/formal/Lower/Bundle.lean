import Lower.Span

/-! Three bit masks encode the quotas for the hidden Black stones.
Mask bit i refers to the five cells of Seg.line i. Indices above 899
are discarded before a scan, including on unrestricted Nat inputs. -/
namespace Renju.Lower

structure Bundle where
  avoid : Nat
  q1 : Nat
  q2 : Nat
  q3 : Nat
  deriving Inhabited, Repr

namespace Bundle

private def walk {α : Type} (step : Nat → α → α) : Nat → Nat → α → α
  | 0, _, a => a
  | n+1, q, a =>
    if q == 0 then a else
    let i := q.log2
    walk step n (q ^^^ bit i) (step i a)

private theorem tail_iff {q i : Nat} (nz : q ≠ 0) :
    (q ^^^ bit q.log2).testBit i = true ↔ q.testBit i = true ∧ i ≠ q.log2 := by
  by_cases e : i = q.log2
  · subst i
    simp [Nat.testBit_xor, Nat.testBit_log2 nz]
  · simp [Nat.testBit_xor, e, Ne.symm e]

private theorem below {q i : Nat} (h : q.testBit i = true) : i ≤ q.log2 := by
  have nz : q ≠ 0 := by intro e; simp [e] at h
  apply Nat.le_of_not_gt
  intro gt
  have z := Nat.testBit_lt_two_pow ((Nat.log2_lt nz).mp gt)
  rw [z] at h
  contradiction

private theorem walk_iff {α : Type} {P : α → Prop} {Q : Nat → Prop}
    {step : Nat → α → α} (step_ok : ∀ i a, P (step i a) ↔ P a ∧ Q i)
    (n q : Nat) (a : α) (bound : ∀ i, q.testBit i = true → i < n) :
    P (walk step n q a) ↔ P a ∧ ∀ i, q.testBit i = true → Q i := by
  induction n generalizing q a with
  | zero =>
    rw [walk]
    exact ⟨fun h => ⟨h, fun i t => False.elim (Nat.not_lt_zero i (bound i t))⟩, And.left⟩
  | succ n ih =>
    by_cases nz : q = 0
    · subst q
      simp [walk]
    have top := Nat.testBit_log2 nz
    have next : ∀ i, (q ^^^ bit q.log2).testBit i = true → i < n := by
      intro i t
      obtain ⟨b, ne⟩ := (tail_iff nz).mp t
      have le := below b
      have := bound _ top
      omega
    simp only [walk, beq_iff_eq, nz, ite_false]
    rw [ih _ _ next, step_ok]
    constructor
    · rintro ⟨⟨pa, t⟩, rem⟩
      refine ⟨pa, fun i h => ?_⟩
      by_cases e : i = q.log2
      · exact e.symm ▸ t
      · exact rem i ((tail_iff nz).mpr ⟨h,e⟩)
    · rintro ⟨pa, ok⟩
      exact ⟨⟨pa,ok _ top⟩, fun i t => ok i ((tail_iff nz).mp t).1⟩

/-- Visit only set bits in descending order, with one accumulator. -/
@[inline] def fold {α : Type} (q : Nat) (step : Nat → α → α) (init : α) : α :=
  let cut := q &&& (2^900 - 1)
  walk step (cut.log2+1) cut init

theorem fold_iff {α : Type} {P : α → Prop} {Q : Nat → Prop}
    {step : Nat → α → α} (step_ok : ∀ i a, P (step i a) ↔ P a ∧ Q i)
    (q : Nat) (init : α) :
    P (fold q step init) ↔ P init ∧ ∀ i, i < 900 → q.testBit i = true → Q i := by
  have cut (i : Nat) : (q &&& (2^900 - 1)).testBit i = true ↔
      q.testBit i = true ∧ i < 900 := by
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
      decide_eq_true_eq]
  unfold fold
  rw [walk_iff step_ok _ _ _ (fun i h => Nat.lt_succ_of_le (below h))]
  simp only [cut]
  grind

/-- Union the masks supplied by f over the indicated windows. -/
@[inline] def scan (q : Nat) (f : Nat → Nat) : Nat :=
  fold q (fun i a => a ||| f i) 0

theorem scan_clear {q x : Nat} {f : Nat → Nat} :
    (scan q f).testBit x = false ↔
      ∀ i, i < 900 → q.testBit i = true → (f i).testBit x = false := by
  have t := fold_iff (P := fun a : Nat => a.testBit x = false)
    (Q := fun i => (f i).testBit x = false)
    (step := fun i a => a ||| f i)
    (fun i a => by simp only [Nat.testBit_or, Bool.or_eq_false_iff]) q 0
  simpa only [scan, Nat.zero_testBit, true_and] using t

theorem scan_iff {q x : Nat} {f : Nat → Nat} :
    (scan q f).testBit x = true ↔
      ∃ i, i < 900 ∧ q.testBit i = true ∧ (f i).testBit x = true := by
  rw [← Bool.not_eq_false, scan_clear]
  simp

@[inline] def windows (i : Nat) : Nat := (Seg.line i).cells

@[inline] def project (q : Nat) : Nat := scan q windows

theorem project_iff {q x : Nat} :
    (project q).testBit x = true ↔
      ∃ i, i < 900 ∧ q.testBit i = true ∧ (windows i).testBit x = true :=
  scan_iff

theorem project_clear {q x : Nat} :
    (project q).testBit x = false ↔
      ∀ i, i < 900 → q.testBit i = true → (windows i).testBit x = false :=
  scan_clear

def Within (q n : Nat) (xs : List Nat) : Prop :=
  ∀ i, i < 900 → q.testBit i = true → hits (windows i) xs ≤ n

def accepts (g : Bundle) (xs : List Nat) : Prop :=
  (∀ u ∈ xs, g.avoid.testBit u = false) ∧
  Within g.q1 1 xs ∧ Within g.q2 2 xs ∧ Within g.q3 3 xs

theorem within_empty {n : Nat} {xs : List Nat} : Within 0 n xs := by
  simp [Within]

theorem within_or {q t n : Nat} {xs : List Nat} :
    Within (q ||| t) n xs ↔ Within q n xs ∧ Within t n xs := by
  simp only [Within,Nat.testBit_or,Bool.or_eq_true]
  grind

theorem accepts_nil (g : Bundle) : g.accepts [] := by
  simp [accepts,Within,hits]

@[inline] def empty : Bundle := ⟨0,0,0,0⟩

theorem empty_accepts (xs : List Nat) : empty.accepts xs := by
  simp [accepts,empty,within_empty]

@[inline] def meet (g h : Bundle) : Bundle :=
  ⟨g.avoid ||| h.avoid,g.q1 ||| h.q1,g.q2 ||| h.q2,g.q3 ||| h.q3⟩

theorem meet_iff {g h : Bundle} {xs : List Nat} :
    (g.meet h).accepts xs ↔ g.accepts xs ∧ h.accepts xs := by
  simp only [accepts,meet,Nat.testBit_or,Bool.or_eq_false_iff,within_or]
  grind

@[inline] def reservePoint (g : Bundle) (w : Nat) : Bundle :=
  {g with avoid := g.avoid ||| bit w}

theorem reserve_iff {g : Bundle} {w : Nat} {xs : List Nat} :
    (g.reservePoint w).accepts xs ↔ g.accepts xs ∧ w ∉ xs := by
  simp only [accepts,reservePoint,Nat.testBit_or,Bool.or_eq_false_iff,bit_test,
    decide_eq_false_iff_not]
  grind

private def caps (f : Nat → Nat) (q n : Nat) (rest : List (Nat × Nat)) :=
  fold q (fun i a => (f i,n)::a) rest

def toGuard (g : Bundle) : Guard :=
  ⟨g.avoid,caps windows g.q3 2 (caps windows g.q2 1 (caps windows g.q1 0 []))⟩

private theorem caps_iff {f : Nat → Nat} {q n d : Nat} {xs : List Nat}
    {cs : List (Nat × Nat)} :
    (∀ c ∈ caps f q n cs, hits c.1 xs ≤ c.2 + d) ↔
    (∀ c ∈ cs, hits c.1 xs ≤ c.2 + d) ∧
      ∀ i, i < 900 → q.testBit i = true → hits (f i) xs ≤ n+d := by
  unfold caps
  exact fold_iff
    (P := fun s : List (Nat × Nat) => ∀ c ∈ s, hits c.1 xs ≤ c.2 + d)
    (Q := fun i => hits (f i) xs ≤ n+d)
    (step := fun i a => (f i,n)::a)
    (fun i a => by rw [List.forall_mem_cons,and_comm]) q cs

private theorem quotas_iff {g : Bundle} {d : Nat} {xs : List Nat} :
    (∀ c ∈ g.toGuard.caps, hits c.1 xs ≤ c.2 + d) ↔
    Within g.q1 d xs ∧ Within g.q2 (1+d) xs ∧ Within g.q3 (2+d) xs := by
  simp only [toGuard,caps_iff,Nat.zero_add,and_assoc,Within]
  exact ⟨And.right,fun t => ⟨by simp,t⟩⟩

theorem accepts_iff {g : Bundle} {xs : List Nat} :
    g.toGuard.accepts xs ↔ g.accepts xs := by
  rw [Guard.accepts,quotas_iff]
  rfl

theorem meet_guard_iff {g h : Bundle} {xs : List Nat} :
    (g.meet h).toGuard.accepts xs ↔ (g.toGuard.meet h.toGuard).accepts xs := by
  rw [Guard.meet_iff,accepts_iff,accepts_iff,accepts_iff,meet_iff]

theorem reserve_guard (g : Bundle) (w : Nat) :
    (g.reservePoint w).toGuard = g.toGuard.reservePoint w := by
  simp only [toGuard, reservePoint, Guard.reservePoint]

theorem zero_iff {m : Nat} {xs : List Nat} :
    hits m xs ≤ 0 ↔ ∀ u ∈ xs, m.testBit u = false := by
  simp only [hits,Nat.le_zero,List.length_eq_zero_iff,List.filter_eq_nil_iff]
  simp

theorem project_zero {q : Nat} {xs : List Nat} :
    (∀ u ∈ xs, (project q).testBit u = false) ↔ Within q 0 xs := by
  constructor
  · exact fun h i hi t => zero_iff.mpr (fun u hu => project_clear.mp (h u hu) i hi t)
  · exact fun h u hu => project_clear.mpr (fun i hi t => zero_iff.mp (h i hi t) u hu)

/-- Permit one more unspecified Black move by decrementing every quota. -/
@[inline] def pull (g : Bundle) : Bundle :=
  ⟨g.avoid ||| project g.q1,g.q2,g.q3,0⟩

theorem pull_iff {g : Bundle} {xs : List Nat} :
    g.pull.accepts xs ↔ (∀ u ∈ xs, g.avoid.testBit u = false) ∧
    Within g.q1 0 xs ∧ Within g.q2 1 xs ∧ Within g.q3 2 xs := by
  simp only [accepts,pull,Nat.testBit_or,Bool.or_eq_false_iff,within_empty,and_true,
    ← project_zero]
  grind

private theorem debit_iff {cs : List (Nat × Nat)} {xs : List Nat} :
    (Guard.debit cs).accepts xs ↔ ∀ c ∈ cs, hits c.1 xs ≤ c.2 := by
  refine ⟨Guard.debit_sound,?_⟩
  induction cs with
  | nil => simp [Guard.debit,Guard.accepts]
  | cons c cs ih =>
    rw [List.forall_mem_cons]
    rintro ⟨t,rest⟩
    have ok := ih rest
    rcases c with ⟨m,_|n⟩
    · refine ⟨fun u h => ?_,ok.2⟩
      rw [Guard.debit,Nat.testBit_or,Bool.or_eq_false_iff]
      exact ⟨zero_iff.mp t u h,ok.1 u h⟩
    · exact ⟨ok.1,List.forall_mem_cons.mpr ⟨t,ok.2⟩⟩

theorem pull_guard_iff {g : Bundle} {xs : List Nat} :
    g.pull.toGuard.accepts xs ↔ g.toGuard.pull.accepts xs := by
  rw [accepts_iff,pull_iff,Guard.pull,Guard.meet_iff,debit_iff]
  have q := quotas_iff (g := g) (xs := xs) (d := 0)
  simp only [Nat.add_zero] at q
  rw [q]
  exact and_congr ⟨fun h => ⟨h,by simp⟩,And.left⟩ Iff.rfl

theorem extend {g : Bundle} {xs : List Nat} {b : Nat}
    (h : g.pull.accepts xs) (hb : g.avoid.testBit b = false) :
    g.accepts (b::xs) :=
  accepts_iff.mp (Guard.extend (pull_guard_iff.mp (accepts_iff.mpr h)) hb)

end Bundle
end Renju.Lower
