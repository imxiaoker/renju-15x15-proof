import Lower.Risk
import Lower.BundleExtra

namespace Renju.Lower.Seg

theorem place_black {B x : Nat} {xs : List Nat} (h : B.testBit x = true) :
    (place B xs).testBit x = true := by
  rw [← Bool.not_eq_false]
  intro e
  have := ((place_clear _ _ _).mp e).1
  simp_all

theorem place_sub {B m : Nat} {xs : List Nat} (h : place B xs &&& m = 0) :
    B &&& m = 0 := by
  rw [disjoint] at h ⊢
  intro x hx
  exact ((place_clear _ _ _).mp (h x hx)).1

theorem place_sep {B W r : Nat} {g : Guard} {xs : List Nat}
    (d : W &&& B = 0) (f : Fits B W r g xs) : W &&& place B xs = 0 := by
  rw [disjoint] at d ⊢
  intro i t
  by_cases h : i ∈ xs
  · exact (f.free i h).2.2
  apply d
  rw [← Bool.not_eq_false]
  exact fun e =>
    Bool.false_ne_true (((place_clear _ _ _).mpr ⟨e,h⟩).symm.trans t)

theorem place_le (i B : Nat) (xs : List Nat) : weight B i ≤ weight (place B xs) i := by
  unfold weight stones
  generalize segment (axis i) (i % 225) = l
  induction l with
  | nil => simp
  | cons y ys ih =>
    cases h : B.testBit y with
    | true => simpa [h,place_black (xs := xs) h] using ih
    | false =>
      cases z : (place B xs).testBit y <;> simp [h,z] <;> omega

/-- The cap for a window can be dropped if too few stones remain hidden
to exceed it. This matters because most checked positions have rank zero. -/
@[inline] def limits (r avoid q1 q2 q3 : Nat) : Bundle :=
  if r == 0 then .empty else
  ⟨avoid,if r > 1 then q1 else 0,if r > 2 then q2 else 0,if r > 3 then q3 else 0⟩

theorem limits_ok {r avoid q1 q2 q3 : Nat} {xs : List Nat}
    (sr : xs.length ≤ r) (h : (limits r avoid q1 q2 q3).accepts xs) :
    (Bundle.mk avoid q1 q2 q3).accepts xs := by
  have few (n q : Nat) (lt : r ≤ n) : Bundle.Within q n xs :=
    fun i _ _ => Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans sr lt)
  unfold limits at h
  split at h
  · rename_i z
    have : xs = [] := List.length_eq_zero_iff.mp (by rw [beq_iff_eq] at z; omega)
    subst xs; exact Bundle.accepts_nil _
  · refine ⟨h.1,?_,?_,?_⟩
    · by_cases e : r > 1
      · simpa only [e,ite_true] using h.2.1
      · exact few _ _ (by omega)
    · by_cases e : r > 2
      · simpa only [e,ite_true] using h.2.2.1
      · exact few _ _ (by omega)
    · by_cases e : r > 3
      · simpa only [e,ite_true] using h.2.2.2
      · exact few _ _ (by omega)

@[inline] def unopposed (B i : Nat) : Bool := B &&& (line i).ends == 0

def immediate (s : Hist) (B : Nat) := every s.f fun i => !unopposed B i

def reserveWins (s : Hist) (B : Nat) : Nat :=
  Bundle.scan s.h fun i => if unopposed B i then (line i).cells else 0

def safety (s : Hist) (B r : Nat) : Bundle :=
  if r == 0 then .empty else limits r (reserveWins s B) s.t s.o s.z

theorem safety_eq (s : Hist) (B r : Nat) :
    safety s B r = limits r (reserveWins s B) s.t s.o s.z := by
  unfold safety
  split
  · rename_i hr
    rw [beq_iff_eq] at hr; subst r; rfl
  · rfl

theorem safety_sound {B W r : Nat} {s : Hist} (gs : s.Good B W) (d : W &&& B = 0)
    (base : immediate s B = true) : NoFive B W r (safety s B r).toGuard := by
  rw [safety_eq]
  intro xs f
  have ok := limits_ok f.size (Bundle.accepts_iff.mp f.ok)
  have sep := place_sep d f
  unfold clear
  rw [beq_iff_eq,disjoint]
  intro b v
  apply Bool.eq_false_iff.mpr
  intro win
  obtain ⟨i,h⟩ := threat_of_win sep (free_iff.mp v) win
  have u : Unblocked B W i := ⟨h.bound,h.valid,h.noWhite⟩
  have a : unopposed B i = true := beq_iff_eq.mpr (place_sub h.noEdge)
  have hi := h.bound
  have mn := place_le i B xs
  have mx := place_weight hi B xs
  have eq := h.weight_eq
  have le : weight B i ≤ 4 := by omega
  have mem := gs.member u le rfl
  have cases : weight B i = 0 ∨ weight B i = 1 ∨ weight B i = 2 ∨
      weight B i = 3 ∨ weight B i = 4 := by omega
  rcases cases with e|e|e|e|e <;> rw [e] at mem
  · have z := Bundle.within_hit ok.2.2.2 hi mem; omega
  · have z := Bundle.within_hit ok.2.2.1 hi mem; omega
  · have z := Bundle.within_hit ok.2.1 hi mem; omega
  · have z : hits (line i).cells xs ≤ 0 := by
      rw [Bundle.zero_iff]
      intro x hx
      have av : (reserveWins s B).testBit x = false := ok.1 _ hx
      have t := Bundle.scan_clear.mp av i hi mem
      simpa [a] using t
    omega
  · have z := every_sound (x := i) base mem
    simp [a] at z

end Renju.Lower.Seg
