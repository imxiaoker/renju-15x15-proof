import Renju.Check

/-!
A cache of small black-stone neighbourhoods to avoid scanning all windows
for every move. The lookup key only proposes a row. Every hit compares the
entire projected Black mask. Uncovered windows and all doubts use the full
checker. Neither the lookup keys nor generated data are axioms.
-/
namespace Renju
namespace LocalCache
open Forbidden

structure Summary where
  suspect : Bool
  fours : List Candidate
  threes : List Candidate
  deriving Inhabited

def Summary.combine (x y : Summary) : Summary :=
  ⟨x.suspect || y.suspect, x.fours ++ y.fours, x.threes ++ y.threes⟩

/-- The five and four-cell cores are retained in full, but we may drop
outlying Black blockers, thereby admitting additional apparent candidates.
For a six, every Black cell visible through m is necessary. -/
def summary (g : Local) (m wide B : Nat) : Summary :=
  let keep := fun a : Band => m &&& a.core == a.core
  let long := g.sixes.any fun s => wide &&& s == s && B &&& s == m &&& s
  ⟨long, candidates B (g.fives.filter keep), candidates B (g.straights.filter keep)⟩

structure Projection where
  mask : Nat
  wide : Nat
  factor : Nat
  offset : Nat
  rows : Array (Nat × Summary)
  deriving Inhabited

private def draw (b d k : Nat) : Nat := Id.run do
  let mut z := bit b
  for i in [:4] do
    if k.testBit i && (4-i)*d ≤ b then z := z ||| bit (b-(4-i)*d)
    if k.testBit (i+4) then z := z ||| bit (b+(i+1)*d)
  return z

/-- Four steps on either side, and b itself. A five containing b
fits in this mask. Extra wraparound bits do no harm. -/
def projection (g : Local) (b d : Nat) : Projection :=
  let m := draw b d 255
  let wide := m ||| bit (b+5*d) ||| (if 5*d ≤ b then bit (b-5*d) else 0)
  let f := if d == 1 then 16 else
    (List.range 9).foldl (fun n j => n ||| bit (j*(d-1))) 0
  let offset := if d == 1 then b else b + 4*d - 8
  let rows := (Array.range 256).map fun k =>
    let B := draw b d k
    (B, summary g m wide B)
  ⟨m,wide,f,offset,rows⟩

@[inline] def lookup (B : Nat) (p : Projection) : Summary :=
  let m := B &&& p.mask
  let k := (m * p.factor) >>> p.offset
  let i := (k &&& 15) ||| ((k >>> 1) &&& 240)
  match p.rows[i]? with
  | none => ⟨true,[],[]⟩
  | some (r,a) => if m == r then a else ⟨true,[],[]⟩

def directions : List Nat := [1,14,15,16]

def covered (g : Local) (ps : List Projection) : Bool :=
  let keep := fun r : Band => ps.any fun p => p.mask &&& r.core == r.core
  g.fives.all keep && g.straights.all keep &&
  g.sixes.all (fun s => ps.any fun p => p.wide &&& s == s)

def locally (b : Nat) : Bool × List Projection :=
  let g := geometry b
  let ps := directions.map (projection g b)
  (covered g ps, ps)

def cache : Array (Bool × List Projection) := (Array.range 225).map locally

def aggregate (B : Nat) : List Projection → Summary
  | [] => ⟨false,[],[]⟩
  | p::ps => (lookup B p).combine (aggregate B ps)

def quick (B W b : Nat) : Bool :=
  match cache[b]? with
  | none => false
  | some (ready,ps) =>
    let a := aggregate B ps
    ready && !a.suspect && !pair W a.fours anyGap && !pair W a.threes anyGap

private def actual (B : Nat) (g : Local) (p : Projection) : Summary :=
  summary g p.mask p.wide (B &&& p.mask)

/-- A cache hit describes precisely the projected board. No injectivity of
the multiplication index is assumed or required. -/
private theorem lookup_ok {B b d : Nat} {g : Local}
    (h : (lookup B (projection g b d)).suspect = false) :
    lookup B (projection g b d) = actual B g (projection g b d) := by
  unfold lookup at h ⊢
  dsimp only at h ⊢
  split <;> rename_i he
  · rw [he] at h; contradiction
  next r a =>
    rw [he] at h
    simp only at h
    split
    next hm =>
      simp only [projection, Array.getElem?_map, Option.map_eq_some_iff] at he
      obtain ⟨j, _, hr⟩ := he
      obtain ⟨hr1, hr2⟩ := Prod.mk.inj hr
      rw [hr1] at hr2
      unfold actual
      rw [beq_iff_eq.mp hm]
      exact hr2.symm
    next hm => rw [ite_eq_right_of_eq_false _ _ (eq_false hm)] at h; contradiction

private theorem parts {B : Nat} {p : Projection} {ps : List Projection}
    (hp : p ∈ ps) (h : (aggregate B ps).suspect = false) :
    (lookup B p).suspect = false ∧
    (∀ r ∈ (lookup B p).fours, r ∈ (aggregate B ps).fours) ∧
    (∀ r ∈ (lookup B p).threes, r ∈ (aggregate B ps).threes) := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    simp only [aggregate, Summary.combine, Bool.or_eq_false_iff] at h ⊢
    rcases List.mem_cons.mp hp with rfl | mem
    · exact ⟨h.1, fun _ hr => List.mem_append.mpr (.inl hr),
        fun _ hr => List.mem_append.mpr (.inl hr)⟩
    obtain ⟨a,c,d⟩ := ih mem h.2
    exact ⟨a, fun r hr => List.mem_append.mpr (.inr (c r hr)),
      fun r hr => List.mem_append.mpr (.inr (d r hr))⟩

private theorem component {B b : Nat} {g : Local} {p : Projection}
    (hp : p ∈ directions.map (projection g b))
    (h : (aggregate B (directions.map (projection g b))).suspect = false) :
    (actual B g p).suspect = false ∧
    (∀ r ∈ (actual B g p).fours, r ∈ (aggregate B (directions.map (projection g b))).fours) ∧
    (∀ r ∈ (actual B g p).threes, r ∈ (aggregate B (directions.map (projection g b))).threes) := by
  have z := parts hp h
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hp
  rw [lookup_ok z.1] at z
  exact z

private theorem retain {B : Nat} {l : List Band} {ps : List Projection}
    (h : ∀ a ∈ l, ∃ p ∈ ps, p.mask &&& a.core = a.core)
    {r : Candidate} (hr : r ∈ candidates B l) :
    ∃ p ∈ ps, r ∈ candidates (B &&& p.mask) (l.filter fun a => p.mask &&& a.core == a.core) := by
  simp only [candidates, List.mem_filterMap] at hr ⊢
  obtain ⟨a, ha, he⟩ := hr
  obtain ⟨p, hp, hm⟩ := h a ha
  refine ⟨p,hp,a,List.mem_filter.mpr ⟨ha,beq_iff_eq.mpr hm⟩,?_⟩
  have h₀ : B &&& a.noBlack = 0 := by
    by_cases ne : B &&& a.noBlack = 0
    · exact ne
    · simp [ne] at he
  have h₁ : (B &&& p.mask) &&& a.noBlack = 0 := by
    rw [Nat.and_comm B p.mask, Nat.and_assoc, h₀]; simp
  rw [h₁, Nat.and_assoc, hm]
  rwa [h₀] at he

private theorem liftPair {W : Nat} {l m : List Candidate}
    (incl : ∀ r ∈ l, r ∈ m) (h : pair W m anyGap = false) :
    pair W l anyGap = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  apply Bool.eq_false_iff.mp h
  simp only [pair, List.any_eq_true, Bool.and_eq_true] at bad ⊢
  obtain ⟨r,hr,hw,s,hs,hc⟩ := bad
  exact ⟨r,incl r hr,hw,s,incl s hs,hc⟩

private theorem quick_sound {B W b : Nat} (h : quick B W b = true) :
    clearGeometry B W b = true := by
  simp only [quick, cache, Array.getElem?_map, Array.getElem?_range] at h
  by_cases hb : b < 225
  · simp only [hb, ite_true, Option.map_some, locally, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hc,hs⟩,hf⟩,ht⟩ := h
    simp only [covered, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hc
    simp only [clearGeometry, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨?_,liftPair ?_ hf⟩,liftPair ?_ ht⟩
    · apply Bool.eq_false_iff.mpr
      intro bad
      obtain ⟨s,hs₁,hit⟩ := List.any_eq_true.mp bad
      obtain ⟨p,hp,hw⟩ := hc.2 s hs₁
      have miss := (component hp hs).1
      apply Bool.eq_false_iff.mp miss
      apply List.any_eq_true.mpr
      refine ⟨s,hs₁,?_⟩
      rw [beq_iff_eq] at hit
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hw, by rw [Nat.and_comm B p.mask, Nat.and_assoc, hit]⟩
    · intro r hr
      obtain ⟨p,hp,ha⟩ := retain hc.1.1 hr
      exact (component hp hs).2.1 r ha
    · intro r hr
      obtain ⟨p,hp,ha⟩ := retain hc.1.2 hr
      exact (component hp hs).2.2 r ha
  · simp [hb] at h

end LocalCache

def fastSafe (B W X b : Nat) : Bool := LocalCache.quick B W b || safe B W X b

def quickVisit (c : Book) : Nat → CheckStep
  | 0, _, _, _, _ => false
  | n+1, p, B, W, X =>
    let b := loc c p
    let T := B ||| bit b
    let R := free T W
    decide (b < 225) && !(B ||| W ||| X).testBit b &&
      fastSafe T W X b && quiet T W X && reserve R X &&
      cover c (quickVisit c n) (addr c (p+2)) T W X (byte c (p+1)) (p+5) R

def quickCheck (data : ByteArray) (turn w : Nat) : Bool :=
  decide (w < 225) && w != 112 &&
    quickVisit (mkBook data turn) 16 1 center (bit w) 0

/-- The optimization is extensionally equal to the reference test. A cache
hit can only establish the first disjunct of the unoptimized test. -/
theorem fastSafe_eq (B W X b : Nat) : fastSafe B W X b = safe B W X b := by
  unfold fastSafe
  cases e : LocalCache.quick B W b
  · rfl
  · simp [safe, LocalCache.quick_sound e]

theorem quickVisit_eq (c : Book) (n : Nat) : quickVisit c n = visit c n := by
  induction n with
  | zero => funext p B W X; simp only [quickVisit, visit]
  | succ n ih =>
    funext p B W X
    simp only [quickVisit, visit, fastSafe_eq, ih]

theorem quickCheck_eq (data : ByteArray) (t w : Nat) :
    quickCheck data t w = check data t w := by
  simp only [quickCheck, check, quickVisit_eq]

end Renju
