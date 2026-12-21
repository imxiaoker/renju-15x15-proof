import Lower.Bundle

/-! Relate the window masks to the `Guard` used by the branch lemmas. -/
namespace Renju.Lower.Bundle

private theorem windows_fun : windows = fun i => (Seg.line i).cells := rfl
theorem windows_eq (i : Nat) : windows i = (Seg.line i).cells := congrFun windows_fun i

theorem within_hit {q n i : Nat} {xs : List Nat} (ok : Within q n xs)
    (hi : i < 900) (h : q.testBit i = true) :
    hits (Seg.line i).cells xs ≤ n := by
  rw [← windows_eq]
  exact ok i hi h

theorem project_hit {q i x : Nat} (hi : i < 900) (h : q.testBit i = true)
    (t : (Seg.line i).cells.testBit x = true) : (project q).testBit x = true := by
  rw [← windows_eq] at t
  exact project_iff.mpr ⟨i,hi,h,t⟩

/-- Occupied points cannot contain a hidden stone, so remove them from the reserved set. -/
@[inline] def clip (g : Bundle) (B W : Nat) : Bundle :=
  {g with avoid := g.avoid &&& free B W}

theorem clip_iff {g : Bundle} {B W : Nat} {xs : List Nat}
    (h : ∀ u ∈ xs, Vacant B W u) : (g.clip B W).accepts xs ↔ g.accepts xs := by
  simp only [accepts,clip]
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun u => forall_congr' fun hu => ?_
  simp [Nat.testBit_and,free_iff.mpr (h u hu)]

theorem fits_clip_iff {g : Bundle} {B W r : Nat} {xs : List Nat} :
    Fits B W r (g.clip B W).toGuard xs ↔ Fits B W r g.toGuard xs := by
  constructor
  · intro h
    exact ⟨h.size,h.free,accepts_iff.mpr ((clip_iff h.free).mp (accepts_iff.mp h.ok))⟩
  · intro h
    exact ⟨h.size,h.free,accepts_iff.mpr ((clip_iff h.free).mpr (accepts_iff.mp h.ok))⟩

theorem covers_clip_iff {g : Bundle} {k B W r : Nat} :
    Covers k B W r (g.clip B W).toGuard ↔ Covers k B W r g.toGuard := by
  simp only [Covers,fits_clip_iff]

theorem fits_meet_iff {g d : Bundle} {B W r : Nat} {xs : List Nat} :
    Fits B W r (g.meet d).toGuard xs ↔
    Fits B W r g.toGuard xs ∧ Fits B W r d.toGuard xs := by
  constructor
  · intro h
    obtain ⟨l,r⟩ := Guard.meet_iff.mp (meet_guard_iff.mp h.ok)
    exact ⟨⟨h.size,h.free,l⟩,⟨h.size,h.free,r⟩⟩
  · rintro ⟨l,r⟩
    exact ⟨l.size,l.free,meet_guard_iff.mpr (Guard.meet_iff.mpr ⟨l.ok,r.ok⟩)⟩

theorem fits_pull_iff {g : Bundle} {B W r : Nat} {xs : List Nat} :
    Fits B W r g.pull.toGuard xs ↔ Fits B W r g.toGuard.pull xs :=
  ⟨fun h => ⟨h.size,h.free,pull_guard_iff.mp h.ok⟩,
    fun h => ⟨h.size,h.free,pull_guard_iff.mpr h.ok⟩⟩

theorem hidden {g : Bundle} {k B W r b : Nat} (universal : Universal k B W r g.toGuard)
    (hb : g.avoid.testBit b = false) :
    Explicit k B W r b g.pull.toGuard :=
  fun xs f => hiddenMove universal hb xs (fits_pull_iff.mp f)

theorem branches {k B W r : Nat} {g d : Bundle}
    (safe : NoFive B W r g.toGuard)
    (generic : Universal k B W r d.toGuard)
    (single : ∀ b, Vacant B W b → d.avoid.testBit b = true →
        Explicit k B W r b g.toGuard) :
    Covers (k+1) B W r (g.meet d.pull).toGuard := by
  intro xs f
  obtain ⟨l,t⟩ := fits_meet_iff.mp f
  have u := fits_pull_iff.mp t
  exact splitBranches safe generic single xs
    ⟨f.size,f.free,Guard.meet_iff.mpr ⟨l.ok,u.ok⟩⟩

end Renju.Lower.Bundle
