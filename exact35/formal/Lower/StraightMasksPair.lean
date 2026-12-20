import Lower.StraightMasks
import Lower.LastPair

/-! The last two Black turns. The mask of relevant six-cell intervals
is shared by the ordinary exit and tags 249 and 251. -/
namespace Renju.Lower.Seg.Filters

def inner (b : Nat) : Nat := grid (fun x => collect fun i => (line i).mid.testBit x) b

@[inline] def live (m : Active) (b : Nat) : Nat :=
  if b == 225 then m.straight else m.straight &&& inner b

theorem live_iff {B W b i : Nat} {m : Active} (good : Good m B W)
    (hb : b ≤ 225) (hi : i < 900) :
    (live m b).testBit i = Seg.active B W b i := by
  by_cases e : b = 225
  · subst b
    simp [live,Seg.active,good.straight_bit i hi]
  have h : b < 225 := by omega
  have x : (inner b).testBit i = (line i).mid.testBit b := by
    rw [inner,grid_get _ h]
    exact Bool.eq_iff_iff.mpr (collect_iff hi)
  simp only [live,Seg.active,beq_iff_eq,e,ite_false,Nat.testBit_and,good.straight_bit i hi,x]
  rw [show (b == 225) = false from beq_eq_false_iff_ne.mpr e,Bool.false_or]

@[inline] def pairClear (s : Hist) (m : Active) (b : Nat) := s.h &&& live m b == 0

@[inline] def blockCells (s : Hist) (m : Active) (b : Nat) (tight : Bool) : Nat :=
  Bundle.scan (s.t &&& live m b) fun i => if tight then (line i).mid else (line i).cells

def pairLimits (s : Hist) (m : Active) (r b : Nat) (tight : Bool) : Bundle :=
  if r == 0 then .empty else
    let mid := live m b
    limits r (blockCells s m b tight)
      (if r > 1 then (if b == 225 && !tight then s.o else s.o &&& mid) else 0)
      (if r > 2 then (if b == 225 then s.z else s.z &&& mid) else 0) 0

theorem pairLimits_eq (s : Hist) (m : Active) (r b : Nat) (tight : Bool) :
    pairLimits s m r b tight =
      limits r (blockCells s m b tight)
        (if b == 225 && !tight then s.o else s.o &&& live m b)
        (if b == 225 then s.z else s.z &&& live m b) 0 := by
  unfold pairLimits limits
  split
  · rfl
  · by_cases a : r > 1 <;> by_cases t : r > 2 <;> simp [a,t]

theorem exclude_trap {s : Hist} {m : Active} {B W r b u : Nat} {tight : Bool} {xs : List Nat}
    (gs : s.Good B W) (good : Good m B W) (e : pairClear s m b = true)
    (f : Fits B W r (pairLimits s m r b tight).toGuard xs)
    (move : b = 225 ∨ b = u) (v : Vacant (place B xs) W u)
    {a : Geometry.Direction} {p : Nat} (op : Straight.OpenSix (place B xs) W a p)
    (fill : Straight.Fills (place B xs) u a p) : False := by
  rw [pairLimits_eq] at f
  have ok := limits_ok f.size (Bundle.accepts_iff.mp f.ok)
  let i := key a p
  have h : Trap (place B xs) W u i := trap_of v op fill
  have bound : b ≤ 225 := by rcases move with rfl|rfl <;> have := v.1 <;> omega
  have z : (live m b).testBit i = true := (live_iff good bound h.bound).trans (active_before h move)
  have hi := h.bound
  have q : Unblocked B W i := ⟨hi,h.valid,h.noWhite⟩
  have mn := place_le i B xs
  have mx := place_weight hi B xs
  have eq := h.weight_eq
  have le : weight B i ≤ 4 := by omega
  have mem := gs.member q le rfl
  have cases : weight B i = 0 ∨ weight B i = 1 ∨ weight B i = 2 ∨ weight B i = 3 := by omega
  rcases cases with e0|e0|e0|e0 <;> rw [e0] at mem
  · have hit := Bundle.within_hit ok.2.2.1 hi (by
      dsimp only; split
      · exact mem
      · exact (by rw [Nat.testBit_and,Bool.and_eq_true]; exact ⟨mem,z⟩))
    omega
  · have hit := Bundle.within_hit ok.2.1 hi (by
      dsimp only; split
      · exact mem
      · exact (by rw [Nat.testBit_and,Bool.and_eq_true]; exact ⟨mem,z⟩))
    omega
  · have no : hits (line i).cells xs ≤ 0 := by
      rw [Bundle.zero_iff]
      intro x hx
      have avoid : (blockCells s m b tight).testBit x = false := ok.1 x hx
      have sub := Bundle.scan_clear.mp avoid i hi (by rw [Nat.testBit_and,Bool.and_eq_true]; exact ⟨mem,z⟩)
      split at sub
      · exact Bool.eq_false_iff.mpr fun hit =>
          Bool.false_ne_true (sub.symm.trans (trap_mid h hx hit))
      · exact sub
    omega
  · have bad := disjoint.mp (beq_iff_eq.mp e) i z
    exact Bool.false_ne_true (bad.symm.trans mem)


theorem pair_sound {B W r : Nat} {m : Active} {s : Hist} {g : Bundle} {tight : Bool}
    (gs : s.Good B W) (good : Good m B W) (width : Width B W 2 r) (safe : NoFive B W r g.toGuard)
    (closed : pairClear s m 225 = true) :
    Covers 2 B W r (g.meet (pairLimits s m r 225 tight)).toGuard := by
  intro xs f
  obtain ⟨fs,fl⟩ := Bundle.fits_meet_iff.mp f
  have d := width.real f
  apply Straight.safe d.black d.sep (safe xs fs) d.space
  intro a p op u v fill
  exact exclude_trap gs good closed fl (.inl rfl) v op fill

theorem forced_sound {B W r b : Nat} {m : Active} {s t : Hist} {g : Bundle}
    (gs : s.Good B W) (gt : t.Good W B) (good : Good m B W) (width : Width B W 2 r)
    (safe : NoFive B W r g.toGuard) (h : (winsForWhite t B W).testBit b = true)
    (closed : pairClear s m b = true) :
    Covers 2 B W r ((g.meet (pairLimits s m r b false)).reservePoint b).toGuard := by
  intro xs f
  obtain ⟨a,ne⟩ := Bundle.reserve_iff.mp (Bundle.accepts_iff.mp f.ok)
  obtain ⟨fs,fl⟩ := Bundle.fits_meet_iff.mp
    (show Fits B W r (g.meet (pairLimits s m r b false)).toGuard xs from
      ⟨f.size,f.free,Bundle.accepts_iff.mpr a⟩)
  have d := width.real f
  obtain ⟨v,w⟩ := white_hit gt h
  have vb : Vacant (place B xs) W b :=
    ⟨v.1,(place_clear _ _ _).mpr ⟨v.2.1,ne⟩,v.2.2⟩
  apply uniqueWhite (safe xs fs) vb w
  intro legal
  obtain ⟨u,vu,next⟩ := Straight.safeAt d.black d.sep (safe xs fs) d.space vb legal
    (fun _ _ op fill => exclude_trap gs good closed fl (.inr rfl) vb op fill)
  exact ⟨u,vu,.inr next⟩

end Renju.Lower.Seg.Filters
