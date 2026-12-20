import Lower.Safety
import Lower.Width

namespace Renju.Lower.Seg
open Geometry

theorem valid_inside {a : Direction} {p : Nat} (hp : p < 225) (h : Inside a p 4)
    (j : Fin 5) : Inside a p j.val := by
  cases a <;> simp [Inside,col,row,Direction.dx,Direction.dy] at h ⊢ <;> omega

theorem white_of {S i u : Nat} (hi : i < 900) (hv : (line i).valid = true)
    (hw : weight S i = 4) (freeU : S.testBit u = false)
    (mem : (line i).cells.testBit u = true) : whiteWin S u = true := by
  have full : weight (S ||| bit u) i = 5 := by
    rw [grow hi freeU,ite_eq_left mem,hw]
  unfold weight stones at full
  have e : (segment (axis i) (i%225)).length = 5 := by simp [segment]
  rw [← e,List.length_filter_eq_length_iff] at full
  rw [get hi] at hv mem
  have m := mem_segment.mp ((marked _ _).mp mem)
  refine (whiteWin_iff _ _).mpr ⟨axis i,i%225,?_,m⟩
  intro j
  exact ⟨valid_inside (Nat.mod_lt _ (by decide)) (inside_iff.mp hv) j,
    full _ (mem_segment.mpr ⟨j,rfl⟩)⟩

def winsForWhite (t : Hist) (B W : Nat) := Bundle.project t.f &&& free B W

theorem white_hit {t : Hist} {B W u : Nat} (g : t.Good W B)
    (h : (winsForWhite t B W).testBit u = true) : Vacant B W u ∧ whiteWin W u = true := by
  rw [winsForWhite,Nat.testBit_and,Bool.and_eq_true] at h
  have v := free_iff.mp h.2
  obtain ⟨i,hi,active,cell⟩ := Bundle.project_iff.mp h.1
  rw [Bundle.windows_eq] at cell
  have z := (g i hi 4 (by decide)).mp active
  exact ⟨v,white_of hi z.1 z.2.2 v.2.2 cell⟩

theorem fits_open {B W b r : Nat} {g : Bundle} {xs : List Nat}
    (f : Fits B W r g.toGuard xs) (v : Vacant B W b) (h : g.avoid.testBit b = true) :
    Vacant (place B xs) W b := by
  refine ⟨v.1,(place_clear _ _ _).mpr ⟨v.2.1,fun t => ?_⟩,v.2.2⟩
  have z := (Bundle.accepts_iff.mp f.ok).1 b t
  exact Bool.false_ne_true (z.symm.trans h)

theorem oneExit {t : Hist} {k B W r u : Nat} {g : Bundle}
    (gt : t.Good W B) (hu : (winsForWhite t B W).testBit u = true)
    (safe : NoFive B W r g.toGuard) {e : Bundle}
    (ans : Explicit k B W r u e.toGuard) :
    Covers (k+1) B W r ((g.meet e).reservePoint u).toGuard := by
  intro xs f
  obtain ⟨t1,t2⟩ := Bundle.reserve_iff.mp (Bundle.accepts_iff.mp f.ok)
  obtain ⟨a,b⟩ := Bundle.meet_iff.mp t1
  obtain ⟨v,z⟩ := white_hit gt hu
  have vu : Vacant (place B xs) W u :=
    ⟨v.1,(place_clear _ _ _).mpr ⟨v.2.1,t2⟩,v.2.2⟩
  exact uniqueWhite (safe xs ⟨f.size,f.free,Bundle.accepts_iff.mpr a⟩) vu z
    (ans xs ⟨f.size,f.free,Bundle.accepts_iff.mpr b⟩ vu)

@[inline] def reserveAll (g : Bundle) (m : Nat) : Bundle := {g with avoid := g.avoid ||| m}

theorem exits {t : Hist} {k B W r : Nat} {g : Bundle}
    (gt : t.Good W B) (safe : NoFive B W r g.toGuard)
    (many : twoEmpty (winsForWhite t B W) = true) :
    Covers (k+1) B W r (reserveAll g (winsForWhite t B W)).toGuard := by
  intro xs f
  have z := Bundle.accepts_iff.mp f.ok
  let m := winsForWhite t B W
  have gp : g.accepts xs := ⟨fun x t => (Bool.or_eq_false_iff.mp (by
    rw [← Nat.testBit_or];exact z.1 x t)).1,z.2⟩
  have ready (u : Nat) (hu : m.testBit u = true) :
      Vacant (place B xs) W u ∧ whiteWin W u = true := by
    obtain ⟨v,w⟩ := white_hit gt hu
    refine ⟨fits_open f v ?_,w⟩
    simp [reserveAll,Nat.testBit_or,show (winsForWhite t B W).testBit u = true from hu]
  simp only [twoEmpty,Bool.and_eq_true,bne_iff_ne] at many
  have top := Nat.testBit_log2 many.1
  obtain ⟨v,w⟩ := ready _ top
  have z' := Nat.testBit_log2 many.2
  let u := (m ^^^ bit m.log2).log2
  have ne : m.log2 ≠ u := by
    change (m ^^^ bit m.log2).testBit u = true at z'
    intro e
    rw [← e,Nat.testBit_xor,top] at z'
    simp at z'
  have rest : m.testBit u = true := by
    change (m ^^^ bit m.log2).testBit u = true at z'
    simpa [Nat.testBit_xor,ne] using z'
  obtain ⟨v',w'⟩ := ready u rest
  exact twoWhite (safe xs ⟨f.size,f.free,Bundle.accepts_iff.mpr gp⟩) v w v' w' ne

end Renju.Lower.Seg
