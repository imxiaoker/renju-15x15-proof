import Lower.Logic

/-!
Each of the three generating reflections preserves the complete rules. We work
with coordinate witnesses so that the treatment of boundaries and the
identification of distinct formations do not depend on a search program.
-/
namespace Renju.Lower
open Geometry FoulSpec

/-- Reflection in the H file. This is an involution on all natural
indices, including the unused rows above bit 224. -/
def reflect (p : Nat) : Nat := 15 * (p / 15) + (14 - p % 15)

@[simp] theorem reflect_col (p : Nat) : reflect p % 15 = 14 - p % 15 := by
  unfold reflect; omega

@[simp] theorem reflect_row (p : Nat) : reflect p / 15 = p / 15 := by
  unfold reflect; omega

@[simp] theorem reflect_twice (p : Nat) : reflect (reflect p) = p := by
  unfold reflect; omega

@[simp] theorem reflect_eq {p q : Nat} : reflect p = reflect q ↔ p = q :=
  ⟨fun h => by simpa using congrArg reflect h, fun h => congrArg _ h⟩

@[simp] theorem reflect_lt {p : Nat} : reflect p < 225 ↔ p < 225 := by
  unfold reflect; omega

inductive Reflection
  | files
  | ranks
  | diagonal

/-- The maps extend to involutions on all indices. This makes it possible
to transport predicates on cells without choosing a finite encoding. -/
def act : Reflection → Nat → Nat
  | .files, p => reflect p
  | .ranks, p => if p < 225 then 15 * (14 - p/15) + p%15 else p
  | .diagonal, p => if p < 225 then 15 * (p%15) + p/15 else p

@[simp] theorem act_lt (r : Reflection) {p : Nat} : act r p < 225 ↔ p < 225 := by
  cases r <;> simp [act] <;> split <;> omega

@[simp] theorem act_twice (r : Reflection) (p : Nat) : act r (act r p) = p := by
  by_cases h : p < 225
  · have h' := (act_lt r).mpr h
    cases r <;> simp only [act,ite_eq_left h, reflect_twice] at h' ⊢ <;> rw [ite_eq_left h'] <;> omega
  · cases r <;> simp [act,h]

@[simp] theorem act_eq {r : Reflection} {p q : Nat} : act r p = act r q ↔ p = q :=
  ⟨fun h => by simpa using congrArg (act r) h, fun h => congrArg _ h⟩

/-- The two sets of stones correspond square by square. -/
def Reflected (r : Reflection) (B C : Nat) : Prop := ∀ i, B.testBit i = C.testBit (act r i)

namespace Reflected
variable {r : Reflection} {B C W U : Nat}

theorem symm (h : Reflected r B C) : Reflected r C B := fun i => by
  simpa using (h (act r i)).symm

theorem single (r : Reflection) (p : Nat) : Reflected r (bit p) (bit (act r p)) := by
  intro i
  simp

theorem union (h : Reflected r B C) (g : Reflected r W U) :
    Reflected r (B ||| W) (C ||| U) := by
  intro i
  simp only [Nat.testBit_or,h i,g i]

theorem place (h : Reflected r B C) (p : Nat) :
    Reflected r (B ||| bit p) (C ||| bit (act r p)) := h.union (single r p)

theorem vacant (h : Reflected r B C) (g : Reflected r W U) {p : Nat} :
    Vacant B W p ↔ Vacant C U (act r p) := by
  simp only [Vacant,act_lt,h p,g p]

private def axis : Reflection → Direction → Direction
  | .diagonal,.east => .south
  | .diagonal,.south => .east
  | .diagonal,a => a
  | _,.se => .sw
  | _,.sw => .se
  | _,a => a

private def reversed : Reflection → Direction → Bool
  | .files,.east => true
  | .files,_ => false
  | .ranks,.east => false
  | .ranks,_ => true
  | .diagonal,.sw => true
  | .diagonal,_ => false

private def newCol : Reflection → Int → Int → Int
  | .files,x,_ => 14 - x
  | .ranks,x,_ => x
  | .diagonal,_,y => y

private def newRow : Reflection → Int → Int → Int
  | .files,_,y => y
  | .ranks,_,y => 14 - y
  | .diagonal,x,_ => x

/-- Corresponding signed offsets are allowed to point outside the board. -/
private def Aligned (r : Reflection) (a d : Direction) (p q : Nat) (k l : Int) : Prop :=
  col d q l = newCol r (col a p k) (row a p k) ∧
  row d q l = newRow r (col a p k) (row a p k)

private theorem Aligned.inside {a d : Direction} {p q : Nat} {k l : Int}
    (h : Aligned r a d p q k l) : Inside a p k ↔ Inside d q l := by
  unfold Inside
  rw [h.1,h.2]
  cases r <;> simp only [newCol,newRow] <;> omega

private theorem inside_index {a : Direction} {p : Nat} {k : Int}
    (ok : Inside a p k) : index a p k < 225 := by
  unfold Inside at ok
  unfold index
  omega

private theorem Aligned.idx {a d : Direction} {p q : Nat} {k l : Int}
    (h : Aligned r a d p q k l) (ok : Inside a p k) :
    index d q l = act r (index a p k) := by
  have bound := inside_index ok
  unfold Inside at ok
  cases r <;> simp only [act, ite_eq_left bound] <;>
    simp only [reflect,index,h.1,h.2,newCol,newRow] <;> omega

private theorem Aligned.occupied {a d : Direction} {p q : Nat} {k l : Int}
    (h : Aligned r a d p q k l) (m : Reflected r B C) :
    Occupied B a p k ↔ Occupied C d q l := by
  unfold Occupied
  rw [← h.inside]
  apply and_congr_right
  intro ok
  rw [h.idx ok,m]

private theorem anchor {a : Direction} {p : Nat} {k : Int}
    (hk : 0 ≤ k) (ok : Inside a p k) : p < 225 := by
  cases a <;> simp [Inside,row,Direction.dy] at ok <;> omega

/-- Reversing a line exchanges its first and last squares. -/
private def start (r : Reflection) (a : Direction) (p : Nat) : Nat :=
  act r (if reversed r a then index a p 4 else p)

private def offset (r : Reflection) (a : Direction) (k : Int) : Int :=
  if reversed r a then 4-k else k

set_option maxHeartbeats 600000 in
private theorem five_align (r : Reflection) {a : Direction} {p : Nat}
    (last : Inside a p 4) (k : Int) :
    Aligned r a (axis r a) p (start r a p) k (offset r a k) := by
  have hp := anchor (by decide) last
  have hl := inside_index last
  cases r <;> cases a <;>
    simp only [Aligned,axis,newCol,newRow,start,offset,reversed,ite_true,
      Bool.false_eq_true,ite_false,act,ite_eq_left hp,ite_eq_left hl] <;>
    simp [index,Inside,col,row,Direction.dx,Direction.dy,reflect] at last ⊢ <;>
    omega

private def turn (r : Reflection) (a : Direction) (k : Fin 5) : Fin 5 :=
  if reversed r a then ⟨4 - k.val,by omega⟩ else k

private theorem turn_val (r : Reflection) (a : Direction) (k : Fin 5) :
    ↑(turn r a k).val = offset r a k.val := by
  cases e : reversed r a <;> simp [turn,offset,e] <;> omega

private theorem turn_turn (r : Reflection) (a : Direction) (k : Fin 5) :
    turn r a (turn r a k) = k := by
  cases e : reversed r a <;> simp [turn,Fin.ext_iff,e] <;> omega

private theorem mapFive (m : Reflected r B C) {a : Direction} {p b : Nat}
    (f : Five B b a p) : Five C (act r b) (axis r a) (start r a p) := by
  have last : Inside a p 4 := (f.1 4).1
  constructor
  · intro k
    have ok := ((five_align r last (turn r a k).val).occupied m).mp (f.1 (turn r a k))
    rw [← turn_val,turn_turn] at ok
    exact ok
  · obtain ⟨k,hk⟩ := f.2
    refine ⟨turn r a k,?_⟩
    rw [turn_val,(five_align r last k.val).idx (f.1 k).1,hk]

private theorem mapExact (m : Reflected r B C) {a : Direction} {p b : Nat}
    (f : Exact B b a p) : Exact C (act r b) (axis r a) (start r a p) := by
  have last : Inside a p 4 := (f.1.1 4).1
  have left := mt ((five_align r last (-1)).occupied m).mpr f.2.1
  have right := mt ((five_align r last 5).occupied m).mpr f.2.2
  refine ⟨mapFive m f.1,?_⟩
  cases e : reversed r a
  · simp only [offset,e,Bool.false_eq_true,ite_false] at left right
    exact ⟨left,right⟩
  · simp only [offset,e,ite_true] at left right
    exact ⟨right,left⟩

private theorem win_imp (h : Reflected r B C) {b : Nat} (w : Win B b) : Win C (act r b) := by
  obtain ⟨a,p,f⟩ := w
  exact ⟨_,_,mapExact h f⟩

theorem win (h : Reflected r B C) (b : Nat) : Win B b ↔ Win C (act r b) := by
  exact ⟨h.win_imp,fun w => by simpa using h.symm.win_imp w⟩

theorem wins_eq (h : Reflected r B C) (b : Nat) :
    (wins B).testBit b = (wins C).testBit (act r b) := by
  apply Bool.eq_iff_iff.mpr
  rw [wins_iff,wins_iff,h]
  exact and_congr Iff.rfl ((h.place b).win b)

private theorem white_imp (h : Reflected r W U) {w : Nat} (winW : whiteWin W w = true) :
    whiteWin U (act r w) = true := by
  obtain ⟨a,p,f⟩ := (whiteWin_iff ..).mp winW
  exact (whiteWin_iff ..).mpr ⟨_,_,mapFive (h.place w) f⟩

theorem white_eq (h : Reflected r W U) (w : Nat) : whiteWin W w = whiteWin U (act r w) := by
  exact Bool.eq_iff_iff.mpr ⟨h.white_imp,fun ok => by simpa using h.symm.white_imp ok⟩

/- Forbidden patterns use intervals based at the newly placed stone.
   In a reversed interval whose last index is n, both the origin
   offset j and the tested offset k are reflected about its midpoint. -/
private def moveJ (r : Reflection) (a : Direction) (n j : Nat) : Nat :=
  if reversed r a then n - j else j

private def moveK (r : Reflection) (a : Direction) (n : Nat) (k : Int) : Int :=
  if reversed r a then n - k else k

set_option maxHeartbeats 400000 in
private theorem local_align (r : Reflection) {j n p : Nat}
    (hj : j ≤ n) (hp : p < 225) (a : Direction) (k : Int) :
    Aligned r a (axis r a) p (act r p) (moveK r a n k - j) (k - moveJ r a n j) := by
  cases r <;> cases a <;>
    simp [Aligned,axis,newRow,newCol,col,row,act,hp,moveJ,moveK,reversed,
      Direction.dx,Direction.dy] <;> omega

private theorem local_edges (r : Reflection) {j n p : Nat} {a : Direction} (hj : j ≤ n)
    (first : Inside a p (0 - (j : Int))) (last : Inside a p ((n : Int) - j)) :
    Inside (axis r a) (act r p) (0 - (moveJ r a n j : Int)) ∧
    Inside (axis r a) (act r p) ((n : Int) - moveJ r a n j) := by
  have hp := anchor (by omega) last
  rw [← (local_align r hj hp a 0).inside, ← (local_align r hj hp a n).inside]
  cases e : reversed r a <;>
    simp only [moveK,e,ite_true,Bool.false_eq_true,ite_false,
      Int.sub_zero,Int.sub_self,first,last,and_self]

private theorem local_point (r : Reflection) {j n p : Nat} (hj : j ≤ n)
    (hp : p < 225) (a : Direction) (i : Nat) (k : Int) :
    point (act r p) (axis r a) (moveJ r a n j) k i ↔
      point p a j (moveK r a n k) (act r i) := by
  have h := local_align r hj hp a k
  unfold point
  rw [← h.inside]
  apply and_congr_right
  intro ok
  rw [h.idx ok]
  exact ⟨fun e => by rw [← e,act_twice], fun e => by rw [e,act_twice]⟩

private def flipSet (r : Reflection) (s : Cells) : Cells := fun i => s (act r i)

private def flipPattern (r : Reflection) (t : Pattern) : Pattern :=
  ⟨flipSet r t.core,flipSet r t.noBlack,flipSet r t.noWhite⟩

private theorem mapFiveTarget (r : Reflection) {b : Nat} {t : Pattern} (target : FiveTarget b t) :
    FiveTarget (act r b) (flipPattern r t) := by
  obtain ⟨a,j,hj,f,l,rfl⟩ := target
  have le : j ≤ 4 := by omega
  have bound : moveJ r a 4 j < 5 := by
    cases e : reversed r a <;> simp [moveJ,e] <;> omega
  have hp := anchor (by omega) l
  obtain ⟨first,last⟩ := local_edges r le f l
  refine ⟨axis r a,moveJ r a 4 j,bound,first,last,?_⟩
  unfold flipPattern toFive
  congr 1 <;> funext i <;> apply propext <;>
    simp only [flipSet,five,local_point r le hp] <;>
    cases e : reversed r a <;> simp [moveK,e,or_assoc,or_comm]

private theorem mapStraight (r : Reflection) {b : Nat} {t : Pattern} (target : StraightTarget b t) :
    StraightTarget (act r b) (flipPattern r t) := by
  obtain ⟨a,j,h0,hj,f,l,rfl⟩ := target
  have le : j ≤ 5 := by omega
  have bound : 0 < moveJ r a 5 j ∧ moveJ r a 5 j < 5 := by
    cases e : reversed r a <;> simp [moveJ,e] <;> omega
  have hp := anchor (by omega) l
  obtain ⟨first,last⟩ := local_edges r le f l
  refine ⟨axis r a,moveJ r a 5 j,bound.1,bound.2,first,last,?_⟩
  unfold flipPattern toStraight
  congr 1 <;> funext i <;> apply propext <;>
    simp only [flipSet,six,five,local_point r le hp] <;>
    cases e : reversed r a <;> simp [moveK,e,or_assoc,or_comm,or_left_comm]

private theorem mapOverline (h : Reflected r B C) {b : Nat} (over : Overline B b) :
    Overline C (act r b) := by
  obtain ⟨a,j,hj,f,l,all⟩ := over
  have le : j ≤ 5 := by omega
  have bound : moveJ r a 5 j < 6 := by
    cases e : reversed r a <;> simp [moveJ,e] <;> omega
  have hp := anchor (by omega) l
  obtain ⟨first,last⟩ := local_edges r le f l
  refine ⟨axis r a,moveJ r a 5 j,bound,first,last,?_⟩
  intro i hi
  unfold stones
  rw [h.symm]
  apply all
  simp only [six,five,local_point r le hp] at hi ⊢
  cases e : reversed r a <;> simpa [moveK,e,or_assoc,or_comm,or_left_comm] using hi

private theorem mapFits (h : Reflected r B C) (g : Reflected r W U) {q : Nat}
    {t : Pattern} {s : Cells} (fits : Fits B W t q s) :
    Fits C U (flipPattern r t) (act r q) (flipSet r s) := by
  obtain ⟨gap,black,white,rfl⟩ := fits
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    change (t.core (act r i) ∧ ¬ C.testBit i = true) ↔ i = act r q
    rw [h.symm]
    change (t.core (act r i) ∧ ¬stones B (act r i)) ↔ _
    rw [gap]
    exact ⟨fun e => by rw [← e,act_twice],fun e => by rw [e,act_twice]⟩
  · intro i hi
    unfold stones
    rw [h.symm]
    exact black _ hi
  · intro i hi
    unfold stones
    rw [g.symm]
    exact white _ hi
  · funext i
    simp only [flipSet,flipPattern,stones,h.symm i]

private theorem mapDouble (r : Reflection) {P Q : Cells → Prop}
    (f : ∀ s, P s → Q (flipSet r s)) (d : Double P) : Double Q := by
  obtain ⟨s,t,ne,ms,mt⟩ := d
  refine ⟨_,_,?_,f s ms,f t mt⟩
  intro eq
  apply ne
  funext i
  simpa [flipSet] using congrFun eq (act r i)

private theorem mapFormations (h : Reflected r B C) (g : Reflected r W U)
    {family family' : Pattern → Prop} {rule rule' : Nat → Prop}
    (targets : ∀ t, family t → family' (flipPattern r t))
    (extension : ∀ q, rule q → rule' (act r q))
    (twice : Double (Formation B W family rule)) :
    Double (Formation C U family' rule') := by
  apply mapDouble r _ twice
  rintro _ ⟨t,q,target,fits,legal⟩
  exact ⟨_,_,targets t target,mapFits h g fits,extension q legal⟩

private theorem mapFresh (h : Reflected r B C) {q : Nat} (fresh : Fresh B q) :
    Fresh C (act r q) := by
  simpa only [Fresh,stones,act_lt r,← h q] using fresh

theorem bounded {q : Nat} (hb : B < 2^225) (hq : q < 225) : B ||| bit q < 2^225 := by
  apply Nat.or_lt_two_pow hb
  rw [bit,Nat.one_shiftLeft]
  exact Nat.pow_lt_pow_right (by decide) hq

private theorem increase {q : Nat} (hq : Fresh B q) : B < B ||| bit q := by
  apply Nat.lt_of_le_of_ne Nat.left_le_or
  intro eq
  have e := congrArg (fun s : Nat => s.testBit q) eq
  apply hq.2
  simpa [stones] using e

/-- For an apparent three, the reflected continuation must be legal.
The recursive call uses the opposite orientation on the extended boards. -/
private theorem mapFoul {B C W U : Nat} (h : Reflected r B C) (g : Reflected r W U) (hb : B < 2^225)
    (hc : C < 2^225) {b : Nat} (bad : Foul B W b) : Foul C U (act r b) := by
  rw [Foul] at bad ⊢
  refine ⟨mt (h.win b).mpr bad.1,?_⟩
  rcases bad.2 with over | fours | threes
  · exact Or.inl (h.mapOverline over)
  · exact Or.inr (Or.inl (mapFormations h g (fun _ => mapFiveTarget r) (fun _ => id) fours))
  · refine Or.inr (Or.inr (mapFormations h g (fun _ => mapStraight r) ?_ threes))
    rintro q ⟨fresh,quiet,legal⟩
    have next := h.place q
    have fresh' := h.mapFresh fresh
    refine ⟨fresh',mt (next.win q).mpr quiet,?_⟩
    intro bad'
    apply legal
    have ib := increase fresh
    have ic := increase fresh'
    have result := mapFoul next.symm g.symm (bounded hc fresh'.1) (bounded hb fresh.1) bad'
    rwa [act_twice] at result
termination_by (2^225 - B) + (2^225 - C)
decreasing_by omega

theorem foul_iff (h : Reflected r B C) (g : Reflected r W U) (hb : B < 2^225)
    (hc : C < 2^225) (b : Nat) : Foul B W b ↔ Foul C U (act r b) :=
  ⟨h.mapFoul g hb hc,fun bad => by simpa using h.symm.mapFoul g.symm hc hb bad⟩

theorem foul_eq (h : Reflected r B C) (g : Reflected r W U) (hb : B < 2^225)
    (hc : C < 2^225) {b : Nat} (ok : b < 225) :
    foul B W b = foul C U (act r b) := by
  apply Bool.eq_iff_iff.mpr
  rw [FoulSpec.foul_iff _ _ _ hb ok,FoulSpec.foul_iff _ _ _ hc ((act_lt r).mpr ok)]
  exact h.foul_iff g hb hc b

theorem width (h : Reflected r B C) (hb : B < 2^225) : C < 2^225 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  have hi' : 225 ≤ act r i := Nat.le_of_not_lt fun lt => Nat.not_le.mpr ((act_lt r).mp lt) hi
  rw [h.symm]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi'))

/-- Transfer every legal Black branch and the White reply chosen on it. -/
theorem holds (h : Reflected r B C) (g : Reflected r W U) (hb : B < 2^225)
    (hc : C < 2^225) {k : Nat} (safe : Holds k B W) : Holds k C U := by
  induction k generalizing B C W U with
  | zero => trivial
  | succ k ih =>
    rw [Holds] at safe ⊢
    intro d vd
    have vb := (h.symm.vacant g.symm).mp vd
    obtain ⟨noWin,answer⟩ := safe _ vb
    refine ⟨(h.symm.wins_eq d).trans noWin,?_⟩
    intro legal
    have hb' := bounded hb vb.1
    have hc' := bounded hc vd.1
    have next := h.symm.place d
    have ok := (next.foul_eq g.symm hc' hb' vd.1).symm.trans legal
    rcases answer ok with last | ⟨w,vw,reply⟩
    · exact Or.inl last
    refine Or.inr ⟨act r w,(next.symm.vacant g).mp vw,?_⟩
    rcases reply with winW | later
    · exact Or.inl ((g.white_eq w).symm.trans winW)
    · exact Or.inr (ih next.symm (g.place w) hb' hc' later)

theorem holds_iff (h : Reflected r B C) (g : Reflected r W U) (hb : B < 2^225)
    (hc : C < 2^225) (k : Nat) : Holds k B W ↔ Holds k C U :=
  ⟨h.holds g hb hc,h.symm.holds g.symm hc hb⟩

end Reflected
end Renju.Lower
