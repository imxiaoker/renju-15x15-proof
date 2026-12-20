import Lower.BundleWordsDirectViews

/-! Tag 252. A move creating two distinct winning replies must lie on
two distinct White windows. The scan records a board of seen cells and
a board of repeated cells, with the set of scanned indices used only
by the proof. -/
namespace Renju.Lower.WordsDirect.Doubles
open Seg Seg.Spoilers

private structure Census where
  seen : Nat
  more : Nat
  used : Nat → Prop
  first : ∀ {i b}, used i → (line i).cells.testBit b = true → seen.testBit b = true
  twice : ∀ {i j b}, i ≠ j → used i → used j → (line i).cells.testBit b = true →
    (line j).cells.testBit b = true → more.testBit b = true

private def start : Census :=
  ⟨0,0,fun _ => False,fun bad => False.elim bad,fun _ bad => False.elim bad⟩

@[inline] private def add (u : Nat) (a : Census) : Census :=
  let c := (line u).cells
  { seen := a.seen ||| c
    more := a.more ||| (a.seen &&& c)
    used := fun i => a.used i ∨ u = i
    first := by
      intro i b h hit
      rw [Nat.testBit_or,Bool.or_eq_true]
      rcases h with prev|rfl
      · exact Or.inl (a.first prev hit)
      exact Or.inr hit
    twice := by
      intro i j b ne l r x y
      rw [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
      rcases l with prev|rfl <;> rcases r with old|rfl
      · exact Or.inl (a.twice ne prev old x y)
      · exact Or.inr ⟨a.first prev x,y⟩
      · exact Or.inr ⟨a.first old y,x⟩
      · exact False.elim (ne rfl) }

def repeatMask (s : Words.Mask) : Nat := (s.fold add start).more

private theorem captured {i : Nat} {s : Words.Mask} (hi : i < 900) (mem : s.view.testBit i = true) :
    (s.fold add start).used i := by
  have eq := Words.Mask.fold_iff (P := fun a : Census => ¬a.used i) (Q := fun u => u ≠ i)
    (step := add) (fun u a => by simp [add]) s start
  exact Classical.byContradiction fun h => (eq.mp h).2 i hi mem rfl

private theorem pair {m : Nat} (h : twoEmpty m = true) :
    ∃ u v, m.testBit u = true ∧ m.testBit v = true ∧ u ≠ v := by
  simp only [twoEmpty,Bool.and_eq_true,bne_iff_ne] at h
  have x := Nat.testBit_log2 h.1
  have y := Nat.testBit_log2 h.2
  have ne : m.log2 ≠ (m ^^^ bit m.log2).log2 := by
    intro eq
    rw [← eq] at y
    simp [Nat.testBit_xor,x] at y
  exact ⟨_,_,x,by simpa [Nat.testBit_xor,ne] using y,ne⟩

private theorem source {B W w u : Nat} {t : Hist}
    (vw : Vacant B W w) (hu : (destinations t (free B W) w).testBit u = true) :
    ∃ i, i < 900 ∧ t.h.testBit i = true ∧ (line i).cells.testBit w = true ∧
      (line i).cells.testBit u = true ∧ (W ||| bit w).testBit u = false := by
  simp only [destinations,without_test,Nat.testBit_and,Bool.and_eq_true,
    Bool.not_eq_true',bit_test,decide_eq_false_iff_not] at hu
  obtain ⟨⟨project,freeU⟩,ne⟩ := hu
  obtain ⟨i,hi,mem,hit⟩ := Bundle.project_iff.mp project
  rw [Bundle.windows_eq] at hit
  rw [Nat.testBit_and,Bool.and_eq_true,touched_bit hi vw.1] at mem
  exact ⟨i,hi,mem.1,mem.2,hit,by simp [Nat.testBit_or,(free_iff.mp freeU).2.2,ne]⟩

private theorem atMostFive (B i : Nat) : weight B i ≤ 5 := by
  unfold weight stones
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  simp [segment]

theorem detected {B W w : Nat} {s : Words.Hist}
    (gt : s.view.Good W B) (vw : Vacant B W w)
    (two : twoEmpty (destinations s.view (free B W) w) = true) :
    (Seg.Spoilers.candidates s.view (free B W)).testBit w = true ∧
    (repeatMask s.rawH).testBit w = true := by
  obtain ⟨u,v,hu,hv,ne⟩ := pair two
  obtain ⟨i,hi,mi,wi,ui,emptyU⟩ := source vw hu
  obtain ⟨j,hj,mj,wj,vj,emptyV⟩ := source vw hv
  have diff : i ≠ j := by
    intro eq
    subst j
    have last : (W ||| bit w ||| bit u).testBit v = false := by
      simp [Nat.testBit_or,emptyV,ne]
    have n := (gt i hi 3 (by decide)).mp mi
    have m := atMostFive (W ||| bit w ||| bit u ||| bit v) i
    rw [grow hi last,grow hi emptyU,grow hi vw.2.2,ite_eq_left wi,ite_eq_left ui,
      ite_eq_left vj,n.2.2] at m
    omega
  refine ⟨?_,(s.rawH.fold add start).twice diff (captured hi mi) (captured hj mj) wi wj⟩
  rw [Seg.Spoilers.candidates,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨Bundle.project_hit hi mi wi,free_iff.mpr vw⟩

end Renju.Lower.WordsDirect.Doubles
