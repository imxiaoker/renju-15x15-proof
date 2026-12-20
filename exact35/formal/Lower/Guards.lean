import Lower.Endgame

/-! A compressed branch may leave earlier Black moves implicit. A mask
records the forbidden cells for those stones. Each (mask, quota minus one)
entry caps their number in that window. No monotonicity of fouls is used. -/
namespace Renju.Lower

def place (B : Nat) : List Nat → Nat
  | [] => B
  | u::xs => place B xs ||| bit u

theorem place_add (B b : Nat) (xs : List Nat) :
    place (B ||| bit b) xs = place B xs ||| bit b := by
  induction xs with
  | nil => rfl
  | cons u xs ih => rw [place,ih,place,swap_stones]

theorem place_clear (B p : Nat) (xs : List Nat) :
    (place B xs).testBit p = false ↔ B.testBit p = false ∧ p ∉ xs := by
  induction xs with
  | nil => simp [place]
  | cons u xs ih =>
    rw [place,Nat.testBit_or,Bool.or_eq_false_iff,ih]
    simp only [List.mem_cons,bit_test,decide_eq_false_iff_not]
    grind

def hits (m : Nat) (xs : List Nat) : Nat := (xs.filter (fun u => m.testBit u)).length

@[simp] theorem hits_add (m b : Nat) (xs : List Nat) :
    hits m (b::xs) = hits m xs + (if m.testBit b then 1 else 0) := by
  cases e : m.testBit b <;> simp [hits,e]

structure Guard where
  avoid : Nat
  caps : List (Nat × Nat)

namespace Guard

def accepts (g : Guard) (xs : List Nat) : Prop :=
  (∀ u ∈ xs, g.avoid.testBit u = false) ∧
  ∀ c ∈ g.caps, hits c.1 xs ≤ c.2 + 1

def meet (g h : Guard) : Guard := ⟨g.avoid ||| h.avoid,g.caps ++ h.caps⟩
def reservePoint (g : Guard) (w : Nat) : Guard := ⟨g.avoid ||| bit w,g.caps⟩

theorem accepts_nil (g : Guard) : g.accepts [] := by simp [accepts,hits]

theorem meet_iff {g h : Guard} {xs : List Nat} :
    (g.meet h).accepts xs ↔ g.accepts xs ∧ h.accepts xs := by
  simp only [accepts,meet,Nat.testBit_or,Bool.or_eq_false_iff,List.mem_append]
  grind

theorem reserve_iff {g : Guard} {w : Nat} {xs : List Nat} :
    (g.reservePoint w).accepts xs ↔ g.accepts xs ∧ w ∉ xs := by
  simp only [accepts,reservePoint,Nat.testBit_or,Bool.or_eq_false_iff,bit_test,decide_eq_false_iff_not]
  grind

/-- Each positive quota drops by one. A quota of one becomes a ban on
every old hidden stone in that window. -/
def debit : List (Nat × Nat) → Guard
  | [] => ⟨0,[]⟩
  | (m,0)::cs => ⟨m ||| (debit cs).avoid,(debit cs).caps⟩
  | (m,j+1)::cs => ⟨(debit cs).avoid,(m,j)::(debit cs).caps⟩

theorem debit_sound {cs : List (Nat × Nat)} {xs : List Nat}
    (h : (debit cs).accepts xs) :
    ∀ c ∈ cs, hits c.1 xs ≤ c.2 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rcases c with ⟨m,j⟩
    cases j with
    | zero =>
      simp only [debit,accepts,Nat.testBit_or,Bool.or_eq_false_iff] at h
      have tail := ih ⟨fun u hu => (h.1 u hu).2,h.2⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hmem
      · have z : xs.filter (fun u => m.testBit u) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x hx
          simp [(h.1 x hx).1]
        simp [hits,z]
      · exact tail _ hmem
    | succ j =>
      simp only [debit,accepts,List.forall_mem_cons] at h
      exact List.forall_mem_cons.mpr ⟨h.2.1,ih ⟨h.1,h.2.2⟩⟩

def pull (g : Guard) : Guard := (Guard.mk g.avoid []).meet (debit g.caps)

theorem extend {g : Guard} {xs : List Nat} {b : Nat}
    (h : g.pull.accepts xs) (hb : g.avoid.testBit b = false) :
    g.accepts (b::xs) := by
  obtain ⟨a,d⟩ := meet_iff.mp h
  refine ⟨List.forall_mem_cons.mpr ⟨hb,a.1⟩,?_⟩
  intro c hc
  have := debit_sound d c hc
  rw [hits_add]
  split <;> omega

end Guard

structure Fits (B W r : Nat) (g : Guard) (xs : List Nat) : Prop where
  size : xs.length ≤ r
  free : ∀ u ∈ xs, Vacant B W u
  ok : g.accepts xs

/-- Interpret a node simultaneously on all represented physical boards. -/
def Covers (k B W r : Nat) (g : Guard) : Prop :=
  ∀ xs, Fits B W r g xs → Holds k (place B xs) W

theorem onBoard {k B W r : Nat} {g : Guard}
    (h : Covers k B W r g) : Holds k B W :=
  h [] ⟨Nat.zero_le _,by simp,g.accepts_nil⟩

theorem actualVacant {B W b : Nat} {xs : List Nat}
    (h : Vacant (place B xs) W b) : Vacant B W b ∧ b ∉ xs := by
  obtain ⟨v,n⟩ := (place_clear B b xs).mp h.2.1
  exact ⟨⟨h.1,v,h.2.2⟩,n⟩

theorem fitsWhite {B W r w : Nat} {g : Guard} {xs : List Nat}
    (h : Fits B W r (g.reservePoint w) xs) (v : Vacant B W w) :
    Vacant (place B xs) W w ∧ Fits B (W ||| bit w) r g xs := by
  obtain ⟨ok,n⟩ := Guard.reserve_iff.mp h.ok
  refine ⟨⟨v.1,(place_clear _ _ _).mpr ⟨v.2.1,n⟩,v.2.2⟩,h.size,?_,ok⟩
  intro u hu
  have ne : w ≠ u := fun e => n (e.symm ▸ hu)
  have hv := h.free u hu
  exact ⟨hv.1,hv.2.1,by simp [Nat.testBit_or,hv.2.2,ne]⟩

end Renju.Lower
