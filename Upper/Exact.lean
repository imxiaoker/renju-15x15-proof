import Renju.Rules
import Upper.Geometry

/-!
The local array used by the foul classifier and the global bit-parallel
verifier use different algorithms for exact fives. Both agree with the
coordinate statement about contiguous runs through the new move.
-/
namespace Renju.Geometry
open Forbidden

private abbrev State := List Band × List Nat × List Band

/-- The bit for the cell at displacement k from b in the given direction.
    Zero means off the board. -/
private def point (b : Nat) (dx dy k : Int) : Nat :=
  let x := (b % 15 : Nat) + k * dx
  let y := (b / 15 : Nat) + k * dy
  if 0 ≤ x ∧ x < 15 ∧ 0 ≤ y ∧ y < 15 then bit (15 * y.toNat + x.toNat) else 0

private def interval (p : Int → Nat) : Band :=
  let v := p 0 ||| p 1 ||| p 2 ||| p 3 ||| p 4
  ⟨v, p (-1) ||| p 5, v⟩

private def update (b : Nat) (dx dy : Int) (j : Nat) (s : State) :
    Id (ForInStep State) :=
  let p := fun k : Int => point b dx dy (k-j)
  if p 0 != 0 && p 4 != 0 then
    let more := fun fs : List Band =>
      if p 5 != 0 then
        let ss := ((interval p).core ||| p 5) :: s.2.1
        if 0 < j && j < 5 then
          let c := p 1 ||| p 2 ||| p 3 ||| p 4
          let tr : Band := ⟨c,p (-1) ||| p 0 ||| p 5 ||| p 6,(interval p).core ||| p 5⟩
          ForInStep.yield (fs,ss,tr :: s.2.2)
        else ForInStep.yield (fs,ss,s.2.2)
      else ForInStep.yield (fs,s.2)
    if j < 5 then more (interval p :: s.1) else more s.1
  else ForInStep.yield s

private def series (b : Nat) (d : Int × Int) (s : State) : Id (ForInStep State) :=
  match d with
  | (dx,dy) => do
    let r ← forIn [:6] s (update b dx dy)
    pure (.yield r)

private def dirs : List (Int × Int) := [(1,0),(0,1),(1,1),(-1,1)]

private theorem local_def (b : Nat) :
    (localGeometry b).fives =
      (forIn dirs ([],[],[]) (series b)).run.1 := by
  rfl

private theorem on_board {b : Nat} (hb : b < 225) :
    geometry b = localGeometry b := by
  change (((Array.range 225).map localGeometry)[b]?).getD default = _
  simp [hb]

private theorem accumulated {α : Type}
    (f : α → State → Id (ForInStep State)) (P : α → Prop) (r : Band)
    (step : ∀ a s, ∃ t : State, f a s = ForInStep.yield t ∧
      (r ∈ t.1 ↔ r ∈ s.1 ∨ P a)) (xs : List α) (s : State) :
    r ∈ (forIn xs s f).run.1 ↔ r ∈ s.1 ∨ ∃ a ∈ xs, P a := by
  induction xs generalizing s with
  | nil => simp [List.forIn_nil]
  | cons a xs ih =>
    obtain ⟨t,ht,mem⟩ := step a s
    rw [List.forIn_cons, ht]
    change r ∈ (forIn xs t f).run.1 ↔ _
    rw [ih, mem]
    simp [or_assoc]

private def records (b : Nat) (r : Band) (dx dy : Int) (j : Nat) : Prop :=
  let p := fun k : Int => point b dx dy (k-j)
  p 0 ≠ 0 ∧ p 4 ≠ 0 ∧ j < 5 ∧ r = interval p

private theorem update_mem (b : Nat) (r : Band) (dx dy : Int) (j : Nat) (s : State) :
    ∃ t : State, update b dx dy j s = ForInStep.yield t ∧
      (r ∈ t.1 ↔ r ∈ s.1 ∨ records b r dx dy j) := by
  simp only [update, records, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  repeat' split
  all_goals
    refine ⟨_,rfl,?_⟩
    try simp only [List.mem_cons]
    grind only

private theorem series_mem (b : Nat) (r : Band) (d : Int × Int) (s : State) :
    ∃ t : State, series b d s = ForInStep.yield t ∧
      (r ∈ t.1 ↔ r ∈ s.1 ∨ ∃ j, records b r d.1 d.2 j) := by
  rcases d with ⟨u,v⟩
  change ∃ t : State, ForInStep.yield (forIn [:6] s (update b u v)).run = ForInStep.yield t ∧ _
  refine ⟨_, rfl, ?_⟩
  rw [Std.Legacy.Range.forIn_eq_forIn_range', accumulated _ _ r (update_mem b r u v)]
  apply or_congr_right
  change (∃ j ∈ List.range' 0 6, records b r u v j) ↔ ∃ j, records b r u v j
  simp only [List.mem_range', Nat.zero_add, Nat.one_mul, exists_eq_right']
  unfold records
  grind only

private theorem records_iff (b : Nat) (r : Band) :
    r ∈ (localGeometry b).fives ↔ ∃ a : Direction, ∃ j, records b r a.dx a.dy j := by
  rw [local_def, accumulated _ _ r (series_mem b r)]
  simp only [List.not_mem_nil, false_or, dirs, List.mem_cons]
  constructor
  · rintro ⟨d,hd,j,hj⟩
    rcases hd with (rfl|rfl|rfl|rfl|e)
    · exact ⟨.east,j,hj⟩
    · exact ⟨.south,j,hj⟩
    · exact ⟨.se,j,hj⟩
    · exact ⟨.sw,j,hj⟩
    · contradiction
  · rintro ⟨a,j,hj⟩
    refine ⟨(a.dx,a.dy),?_,j,hj⟩
    cases a <;> simp [Direction.dx,Direction.dy]

private def span (a : Direction) (p : Nat) := point p a.dx a.dy

private theorem placed (a : Direction) (p : Nat) (k : Int)
    (h : Inside a p k) : span a p k = bit (index a p k) := by
  simp only [span,point]
  split
  case isFalse n => exact (n h).elim
  change bit (15 * (row a p k).toNat + (col a p k).toNat) = _
  unfold Inside at h
  unfold index
  congr 1
  omega

private theorem offboard (a : Direction) (p : Nat) (k : Int)
    (h : ¬ Inside a p k) : span a p k = 0 := by
  simp only [span, point]
  split
  case isTrue t => exact (h t).elim
  rfl

private theorem span_nonzero (a : Direction) (p : Nat) (k : Int) :
    span a p k ≠ 0 ↔ Inside a p k := by
  refine ⟨fun ne => Classical.byContradiction fun h => ne (offboard a p k h), fun h => ?_⟩
  rw [placed a p k h]
  have t : (bit (index a p k)).testBit (index a p k) = true := by simp
  intro z; simp [z] at t

private theorem idx0 (a : Direction) (p : Nat) : index a p 0 = p := by
  have := Nat.mod_add_div p 15
  simp [index,col,row]
  omega

private theorem index_le {a : Direction} {p : Nat} {z : Int}
    (h : Inside a p z) : index a p z < 225 := by
  unfold Inside at h
  unfold index
  omega

private theorem translate {a : Direction} {p : Nat} {z : Int}
    (h : Inside a p z) (k : Int) :
    col a (index a p z) k = col a p (z+k) ∧ row a (index a p z) k = row a p (z+k) := by
  unfold Inside at h
  have hx : Int.ofNat (index a p z % 15) = col a p z := by unfold index; simp only [Int.ofNat_eq_natCast]; omega
  have hy : Int.ofNat (index a p z / 15) = row a p z := by unfold index; simp only [Int.ofNat_eq_natCast]; omega
  simp only [col,row, hx,hy, Int.add_mul]
  simp [Int.add_assoc]

private theorem idx_translate {a : Direction} {p : Nat} {z : Int}
    (h : Inside a p z) (k : Int) :
    index a (index a p z) k = index a p (z+k) := by
  change (15 * row a (index a p z) k + col a (index a p z) k).toNat = _
  rw [(translate h k).1,(translate h k).2]
  rfl

private theorem span_translate {a : Direction} {p : Nat} {z : Int}
    (h : Inside a p z) (k : Int) :
    span a (index a p z) k = span a p (z+k) := by
  have hi : Inside a (index a p z) k ↔ Inside a p (z+k) := by
    unfold Inside
    rw [(translate h k).1,(translate h k).2]
  by_cases v : Inside a p (z+k)
  · rw [placed _ _ _ (hi.mpr v), placed _ _ _ v, idx_translate h k]
  · rw [offboard _ _ _ (fun w => v (hi.mp w)), offboard _ _ _ v]

private theorem on_segment {a : Direction} {p : Nat}
    (hp : p < 225) (v : Inside a p 4) (k : Fin 5) : Inside a p k.val := by
  cases a <;> simp [Inside, row, col, Direction.dx, Direction.dy] at v ⊢ <;> omega

private def Segment (a : Direction) (p b : Nat) : Prop :=
  (∀ k : Fin 5, Inside a p k.val) ∧ (∃ k : Fin 5, index a p k.val = b)

private theorem rebase (b : Nat) (r : Band) (a : Direction) :
    (∃ j, records b r a.dx a.dy j) ↔
    ∃ p, Segment a p b ∧ r = interval (span a p) := by
  constructor
  · rintro ⟨j,h⟩
    change span a b (0 - (j:Int)) ≠ 0 ∧ span a b (4 - (j:Int)) ≠ 0 ∧
      j < 5 ∧ r = interval (fun k => span a b (k - j)) at h
    rw [span_nonzero,span_nonzero] at h
    obtain ⟨first,last,hj,hr⟩ := h
    refine ⟨index a b (0-j),⟨?_,?_⟩,?_⟩
    · have v : Inside a (index a b (0-j)) 4 := by
        unfold Inside
        rw [(translate first 4).1,(translate first 4).2,
          show (0 - (j : Int)) + 4 = 4 - j by omega]
        exact last
      exact on_segment (index_le first) v
    · refine ⟨⟨j,hj⟩,?_⟩
      change index a _ (j : Int) = b
      rw [idx_translate first, Int.sub_add_cancel, idx0]
    · rw [hr]
      apply congrArg interval
      funext k
      rw [span_translate first, show (0 - (j : Int)) + k = k - j by omega]
  · rintro ⟨p,⟨valid,j,rfl⟩,hr⟩
    refine ⟨j.val,?_⟩
    change span a (index a p j.val) (0 - (j.val:Int)) ≠ 0 ∧
      span a (index a p j.val) (4 - (j.val:Int)) ≠ 0 ∧ j.val < 5 ∧
      r = interval (fun k => span a (index a p j.val) (k - j.val))
    have shift (k : Int) : span a (index a p j.val) (k - j.val) = span a p k := by
      rw [span_translate (valid j),show (j.val : Int) + (k - j.val) = k by omega]
    simp only [shift,span_nonzero]
    exact ⟨valid 0,valid 4,j.isLt,hr⟩

private theorem local_intervals {b : Nat} (hb : b < 225) (r : Band) :
    r ∈ (geometry b).fives ↔
    ∃ a p, Segment a p b ∧ r = interval (span a p) := by
  rw [on_board hb,records_iff]
  exact exists_congr fun a => rebase b r a

private theorem covers (B s : Nat) : B &&& s = s ↔ sub s B := by
  constructor
  · intro h k hk
    have t := congrArg (fun v : Nat => v.testBit k) h
    simpa [hk] using t
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    cases e : s.testBit k with
    | true => simp [e,h k e]
    | false => simp [e]

private theorem sub_or (B s t : Nat) : sub (s ||| t) B ↔ sub s B ∧ sub t B := by
  simp only [sub,Nat.testBit_or, Bool.or_eq_true]
  grind only

private theorem avoids_or (B s t : Nat) :
    B &&& (s ||| t) = 0 ↔ B &&& s = 0 ∧ B &&& t = 0 := by
  rw [Nat.and_or_distrib_left]
  constructor
  · intro h
    have ch (i : Nat) := congrArg (fun n : Nat => n.testBit i) h
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
      specialize ch i <;> simp only [Nat.testBit_or,Nat.zero_testBit,Bool.or_eq_false_iff] at ch ⊢
    · exact ch.1
    · exact ch.2
  · rintro ⟨h,h'⟩; simp [h,h']

private theorem near (B : Nat) (a : Direction) (p : Nat) (k : Int)
    (h : Inside a p k) : sub (span a p k) B ↔ Occupied B a p k := by
  rw [placed a p k h]
  simp [sub,Occupied,h]

private theorem far (B : Nat) (a : Direction) (p : Nat) (k : Int) :
    B &&& span a p k = 0 ↔ ¬Occupied B a p k := by
  by_cases h : Inside a p k
  · rw [placed a p k h]
    simp only [Occupied,h,true_and,Bool.not_eq_true]
    constructor
    · intro e
      have t := congrArg (fun n : Nat => n.testBit (index a p k)) e
      simpa using t
    · intro e
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases same : index a p k = i
      · subst i; simp [e]
      · simp [same]
  · simp [offboard a p k h,Occupied,h]

private theorem full5 (B : Nat) (a : Direction) (p : Nat)
    (v : ∀ k : Fin 5, Inside a p k.val) :
    sub (interval (span a p)).core B ↔ ∀ k : Fin 5, Occupied B a p k.val := by
  have z0 : Inside a p 0 := v 0
  have z1 : Inside a p 1 := v 1
  have z2 : Inside a p 2 := v 2
  have z3 : Inside a p 3 := v 3
  have z4 : Inside a p 4 := v 4
  simp only [interval,sub_or,near _ _ _ _ z0,near _ _ _ _ z1,near _ _ _ _ z2,near _ _ _ _ z3,
    near _ _ _ _ z4]
  constructor
  · rintro ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ k
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · exact fun h => ⟨⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩,h 4⟩

private theorem fit (B b : Nat) (a : Direction) (p : Nat) (sg : Segment a p b) :
    (B &&& (interval (span a p)).core = (interval (span a p)).core ∧
     B &&& (interval (span a p)).noBlack = 0) ↔ Exact B b a p := by
  rw [covers,full5 B a p sg.1]
  simp only [interval,avoids_or,far,Exact,Five,sg.2,and_true]

/-- The local classifier recognizes exactly the contiguous Black fives
    through b on the occupied board, including those at the edges. -/
theorem local_exact_iff (B b : Nat) (hb : b < 225) :
    Forbidden.exact B b = true ↔ ∃ a p, Exact B b a p := by
  simp only [Forbidden.exact,List.any_eq_true, Bool.and_eq_true,beq_iff_eq,local_intervals hb]
  constructor
  · rintro ⟨r,⟨a,p,sg,rfl⟩,checks⟩
    exact ⟨a,p,(fit B b a p sg).mp checks⟩
  · rintro ⟨a,p,h⟩
    have sg : Segment a p b := ⟨fun k => (h.1.1 k).1,h.1.2⟩
    exact ⟨interval (span a p),⟨a,p,sg,rfl⟩,(fit B b a p sg).mpr h⟩

/-- The global finishing mask and the local exact-five precedence test
    used in recursive foul classification agree on every new Black move. -/
theorem wins_local (B b : Nat) (hb : b < 225) (fresh : B.testBit b = false) :
    (wins B).testBit b = Forbidden.exact (B ||| bit b) b := by
  apply Bool.eq_iff_iff.mpr
  rw [wins_iff,local_exact_iff _ _ hb]
  simp [fresh]

end Renju.Geometry
