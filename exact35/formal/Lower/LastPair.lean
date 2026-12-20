import Lower.Transitions

namespace Renju.Lower.Seg

/-- A forced move lies in the four interior squares. The index 225 allows
any move. No condition is put on moves outside that set in the forced case. -/
@[inline] def active (B W b i : Nat) : Bool :=
  openBand (line i) B W && (b == 225 || (line i).mid.testBit b)

def pairClear (s : Hist) (B W b : Nat) := every s.h fun i => !active B W b i

def blockCells (s : Hist) (B W b : Nat) (tight : Bool) : Nat :=
  Bundle.scan s.t fun i =>
    if active B W b i then (if tight then (line i).mid else (line i).cells) else 0

def selected (q B W b : Nat) := Bundle.scan q fun i => if active B W b i then bit i else 0

def pairLimits (s : Hist) (B W r b : Nat) (tight : Bool) : Bundle :=
  if r == 0 then .empty else
    let choose := fun q => if b == 225 && !tight then q else selected q B W b
    limits r (blockCells s B W b tight)
      (if r > 1 then choose s.o else 0)
      (if r > 2 then (if b == 225 then s.z else selected s.z B W b) else 0) 0

/-- The expensive computations are not needed when the number of omitted
stones is less than the quota. -/
theorem pairLimits_eq (s : Hist) (B W r b : Nat) (tight : Bool) :
    pairLimits s B W r b tight =
      limits r (blockCells s B W b tight)
        (if b == 225 && !tight then s.o else selected s.o B W b)
        (if b == 225 then s.z else selected s.z B W b) 0 := by
  unfold pairLimits limits
  split
  · rfl
  · by_cases a : r > 1 <;> by_cases t : r > 2 <;> simp [a,t]

theorem active_before {B W u b i : Nat} {xs : List Nat}
    (h : Trap (place B xs) W u i) (move : b = 225 ∨ b = u) :
    active B W b i = true := by
  have z := h.opened
  simp only [openBand,Bool.and_eq_true,beq_iff_eq] at z
  simp only [active,openBand,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  exact ⟨⟨⟨z.1.1,place_sub z.1.2⟩,z.2⟩,move.imp_right fun (e : b = u) => e.symm ▸ h.hole⟩

theorem trap_mid {B W b i : Nat} {xs : List Nat} {x : Nat}
    (h : Trap (place B xs) W b i) (t : x ∈ xs)
    (cell : (line i).cells.testBit x = true) : (line i).mid.testBit x = true := by
  have g := h.opened
  simp only [openBand, Bool.and_eq_true,beq_iff_eq, clear_union] at g
  have no := g.1.2.1
  rw [get h.bound] at cell no ⊢
  simp only [make,clear_union] at no
  have ne : i%225 ≠ x := by
    intro eq
    have missing := disjoint.mp no.1 x (by simp [eq])
    exact ((place_clear _ _ _).mp missing).2 t
  exact (show (without (make (axis i) (i%225)).cells (bit (i%225))).testBit x = true from
    by simp [cell,ne])

theorem selected_bit {q B W b i : Nat} (hi : i < 900)
    (t : q.testBit i = true) (a : active B W b i = true) :
    (selected q B W b).testBit i = true := by
  apply Bundle.scan_iff.mpr
  exact ⟨i,hi,t,by simp [a]⟩

theorem exclude_trap {s : Hist} {B W r b u : Nat} {tight : Bool} {xs : List Nat}
    (gs : s.Good B W) (e : pairClear s B W b = true)
    (f : Fits B W r (pairLimits s B W r b tight).toGuard xs)
    (move : b = 225 ∨ b = u) (v : Vacant (place B xs) W u)
    {a : Geometry.Direction} {p : Nat} (op : Straight.OpenSix (place B xs) W a p)
    (fill : Straight.Fills (place B xs) u a p) : False := by
  rw [pairLimits_eq] at f
  have ok := limits_ok f.size (Bundle.accepts_iff.mp f.ok)
  let i := key a p
  have h : Trap (place B xs) W u i := trap_of v op fill
  have z := active_before h move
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
      · exact selected_bit hi mem z)
    omega
  · have hit := Bundle.within_hit ok.2.1 hi (by
      dsimp only; split
      · exact mem
      · exact selected_bit hi mem z)
    omega
  · have no : hits (line i).cells xs ≤ 0 := by
      rw [Bundle.zero_iff]
      intro x hx
      have avoid : (blockCells s B W b tight).testBit x = false := ok.1 x hx
      have sub := Bundle.scan_clear.mp avoid i hi mem
      rw [ite_eq_left z] at sub
      split at sub
      · exact Bool.eq_false_iff.mpr fun hit =>
          Bool.false_ne_true (sub.symm.trans (trap_mid h hx hit))
      · exact sub
    omega
  · have bad := every_sound (x := i) e mem
    simp [z] at bad


theorem pair_sound {B W r : Nat} {s : Hist} {g : Bundle} {tight : Bool}
    (gs : s.Good B W) (width : Width B W 2 r) (safe : NoFive B W r g.toGuard)
    (closed : pairClear s B W 225 = true) :
    Covers 2 B W r (g.meet (pairLimits s B W r 225 tight)).toGuard := by
  intro xs f
  obtain ⟨fs,fl⟩ := Bundle.fits_meet_iff.mp f
  have d := width.real f
  apply Straight.safe d.black d.sep (safe xs fs) d.space
  intro a p op u v fill
  exact exclude_trap gs closed fl (.inl rfl) v op fill

theorem forced_sound {B W r b : Nat} {s t : Hist} {g : Bundle}
    (gs : s.Good B W) (gt : t.Good W B) (width : Width B W 2 r)
    (safe : NoFive B W r g.toGuard) (h : (winsForWhite t B W).testBit b = true)
    (closed : pairClear s B W b = true) :
    Covers 2 B W r ((g.meet (pairLimits s B W r b false)).reservePoint b).toGuard := by
  intro xs f
  obtain ⟨a,ne⟩ := Bundle.reserve_iff.mp (Bundle.accepts_iff.mp f.ok)
  obtain ⟨fs,fl⟩ := Bundle.fits_meet_iff.mp
    (show Fits B W r (g.meet (pairLimits s B W r b false)).toGuard xs from
      ⟨f.size,f.free,Bundle.accepts_iff.mpr a⟩)
  have d := width.real f
  obtain ⟨v,w⟩ := white_hit gt h
  have vb : Vacant (place B xs) W b :=
    ⟨v.1,(place_clear _ _ _).mpr ⟨v.2.1,ne⟩,v.2.2⟩
  apply uniqueWhite (safe xs fs) vb w
  intro legal
  obtain ⟨u,vu,next⟩ := Straight.safeAt d.black d.sep (safe xs fs) d.space vb legal
    (fun _ _ op fill => exclude_trap gs closed fl (.inr rfl) vb op fill)
  exact ⟨u,vu,.inr next⟩

end Renju.Lower.Seg
