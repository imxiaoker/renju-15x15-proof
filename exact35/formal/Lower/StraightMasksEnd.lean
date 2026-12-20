import Lower.StraightMasksPair
import Lower.StraightForks

/-! The immediate-win and fork checks share the precomputed boundary
mask. Hidden stones are still tested with the same occupancy quotas. -/
namespace Renju.Lower.Seg.Filters

@[inline] def immediate (s : Hist) (m : Active) : Bool := s.f &&& m.unopposed == 0

private theorem blocked {s : Hist} {m : Active} {B W i : Nat}
    (g : Good m B W) (ok : immediate s m = true) (hi : i < 900)
    (mem : s.f.testBit i = true) : unopposed B i = false := by
  rw [← g.ends_bit i hi]
  exact disjoint.mp ((Nat.and_comm _ _).trans (beq_iff_eq.mp ok)) i mem

def safety (s : Hist) (m : Active) (r : Nat) : Bundle :=
  if r == 0 then .empty else
  ⟨project m s.h,if r > 1 then s.t else 0,if r > 2 then s.o else 0,if r > 3 then s.z else 0⟩

theorem safety_eq {m : Active} {B W : Nat} (g : Good m B W) (s : Hist) (r : Nat) :
    safety s m r = Seg.safety s B r := by
  rw [safety,reserve_eq g,Seg.safety_eq]
  unfold limits
  split <;> rfl

theorem safety_sound {B W r : Nat} {s : Hist} {m : Active} (gs : s.Good B W) (good : Good m B W) (d : W &&& B = 0)
    (base : immediate s m = true) : NoFive B W r (safety s m r).toGuard := by
  rw [safety_eq good,Seg.safety_eq]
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
  · exact Bool.false_ne_true ((blocked good base hi mem).symm.trans a)


def guard (s : Hist) (m : Active) (r links : Nat) : Bundle :=
  if r == 0 then .empty else
    limits r (project m s.h ||| project m s.t ||| links) s.o s.z 0

def spoilers (s t : Hist) (B W r : Nat) (m : Active) : Nat × Bundle :=
  let F := free B W
  let forks := Spoilers.Repeated.fast t F
  (without F (without forks.1 (project m s.h)),guard s m r forks.2)

theorem spoilers_eq {m : Active} {B W : Nat} {s t : Hist} {r : Nat}
    (gt : t.Good W B) (g : Good m B W) :
    spoilers s t B W r m = Seg.spoilers s t B W r := by
  simp only [spoilers,guard,Seg.spoilers,Spoilers.guard,Spoilers.Repeated.eq gt,
    project_eq g,Seg.reserveWins,Spoilers.openTwos]

open Spoilers

private theorem no_hidden {B i mask : Nat} {xs : List Nat}
    (hi : i < 900) (open_i : unopposed B i = true) (member : mask.testBit i = true)
    (av : ∀ x ∈ xs, (Bundle.scan mask
      (fun j => if unopposed B j then (line j).cells else 0)).testBit x = false) :
    hits (line i).cells xs ≤ 0 := by
  rw [Bundle.zero_iff]
  intro x hx
  have z := Bundle.scan_clear.mp (av x hx) i hi member
  simpa only [ite_eq_left open_i] using z

private theorem clear_black_mask {s : Hist} {m : Active} {B W r b P : Nat} {xs : List Nat}
    (gs : s.Good B W) (good : Good m B W) (d : W &&& B = 0) (now : immediate s m = true)
    (f : Fits B W r (Spoilers.guard s B r P).toGuard xs)
    (v : Vacant B W b) (miss : (reserveWins s B).testBit b = false) :
    clear (place B xs ||| bit b) W = true := by
  have ok := guard_ok f
  have sep : W &&& place B (b::xs) = 0 := white_add (place_sep d f) v.2.2
  unfold clear
  rw [beq_iff_eq,disjoint]
  intro p hp
  apply Bool.eq_false_iff.mpr
  intro win
  obtain ⟨i,h⟩ := threat_of_win sep (free_iff.mp hp) win
  have u : Unblocked B W i := ⟨h.bound,h.valid,h.noWhite⟩
  have a : unopposed B i = true := beq_iff_eq.mpr (place_sub h.noEdge)
  have hi := h.bound
  have mn := place_le i B (b::xs)
  have mx := place_weight hi B (b::xs)
  rw [hits_add] at mx
  have eq := h.weight_eq
  have le : weight B i ≤ 4 := by omega
  have mem := gs.member u le rfl
  have cases : weight B i = 0 ∨ weight B i = 1 ∨ weight B i = 2 ∨
      weight B i = 3 ∨ weight B i = 4 := by omega
  rcases cases with e|e|e|e|e <;> rw [e] at mem
  · have z := Bundle.within_hit ok.2.2 hi mem
    split at mx <;> omega
  · have z := Bundle.within_hit ok.2.1 hi mem
    split at mx <;> omega
  · have z := no_hidden (mask := s.t) (xs := xs) hi a mem (fun x hx => (ok.1 x hx).1.2)
    split at mx <;> omega
  · have z := no_hidden (mask := s.h) (xs := xs) hi a mem (fun x hx => (ok.1 x hx).1.1)
    have mb : (line i).cells.testBit b = false := by
      have t := Bundle.scan_clear.mp miss i hi mem
      simpa only [ite_eq_left a] using t
    rw [mb] at mx
    simp only [Bool.false_eq_true,ite_false] at mx
    omega
  · exact Bool.false_ne_true ((blocked good now hi mem).symm.trans a)

private theorem clear_white {B W w : Nat} (h : clear B W = true) :
    clear B (W ||| bit w) = true := by
  unfold clear
  rw [beq_iff_eq,disjoint]
  intro p hp
  have v := free_iff.mp hp
  have t := v.2.2
  rw [Nat.testBit_or,Bool.or_eq_false_iff] at t
  exact noWin h p ⟨v.1,v.2.1,t.1⟩

private theorem blank {B W b u : Nat} {xs : List Nat}
    (v : Vacant B W u) (miss : b ≠ u) (notHidden : u ∉ xs) :
    Vacant (place B xs ||| bit b) W u := by
  have e := (place_clear B u xs).mpr ⟨v.2.1,notHidden⟩
  exact ⟨v.1,by simp [Nat.testBit_or,e,miss],v.2.2⟩


private theorem covered {F A R b : Nat} (v : F.testBit b = true)
    (h : (without F (without A R)).testBit b = false) :
    A.testBit b = true ∧ R.testBit b = false := by
  simpa [v] using h

private theorem fork_wins {t : Hist} {B W k b : Nat} {xs : List Nat} (gt : t.Good W B)
    (hk : 1 ≤ k) (ready : (collectForks t (free B W)).1.testBit b = true)
    (quiet : clear (place B xs ||| bit b) W = true)
    (av : ∀ x ∈ xs, (collectForks t (free B W)).2.testBit x = false) :
    Answer k (place B xs) W b := by
  obtain ⟨w,hw,hw',answer⟩ := find_fork ready
  obtain ⟨used,bw,u,v,hu,hv,ne,bu,bv⟩ := Spoilers.exits answer
  have vw := available hw'
  have keep (x : Nat) (hx : x ∈ xs) : w ≠ x ∧
      (destinations t (free B W) w).testBit x = false := by
    have ok := protected_fork (av x hx) hw hw'
    rw [used,Nat.testBit_or,Bool.or_eq_false_iff,bit_test,decide_eq_false_iff_not] at ok
    exact ok
  have next (p : Nat) (hp : (destinations t (free B W) w).testBit p = true)
      (bp : b ≠ p) :
      Vacant (place B xs ||| bit b) (W ||| bit w) p ∧ whiteWin (W ||| bit w) p = true := by
    obtain ⟨vp,i,hi,valid,four,cell⟩ := window gt vw hp
    have fresh : p ∉ xs := fun t => Bool.false_ne_true ((keep p t).2.symm.trans hp)
    exact ⟨blank vp bp fresh,white_of hi valid four vp.2.2 cell⟩
  obtain ⟨vu,wu⟩ := next _ hu bu
  obtain ⟨vv,wv⟩ := next _ hv bv
  intro _
  refine ⟨w,blank vw bw (fun hx => (keep w hx).1 rfl),Or.inr ?_⟩
  cases k with
  | zero => omega
  | succ k => exact twoWhite (clear_white quiet) vu wu vv wv ne


theorem spoilers_sound {s t : Hist} {B W k r : Nat} {m : Active}
    (gs : s.Good B W) (gt : t.Good W B) (good : Good m B W)
    (width : Width B W (k+1) r) (hk : 1 ≤ k) (now : immediate s m = true) :
    ∀ b, Vacant B W b → (spoilers s t B W r m).1.testBit b = false →
      Explicit k B W r b (spoilers s t B W r m).2.toGuard := by
  rw [spoilers_eq gt good]
  intro b vb miss xs f _
  simp only [Seg.spoilers] at miss f
  obtain ⟨ready,avoid⟩ := covered (free_iff.mpr vb) miss
  have quiet := clear_black_mask gs good width.sep now f vb avoid
  exact fork_wins gt hk ready quiet (fun x hx => ((Spoilers.guard_ok f).1 x hx).2)

end Renju.Lower.Seg.Filters
