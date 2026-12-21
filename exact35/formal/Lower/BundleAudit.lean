import Lower.BundleVisit

/-!
Test move order, mask boundaries and quota updates, then list the axioms used by the
lemmas.
-/
namespace Renju.Lower.Bundle

private def emit (b c : Nat) : Option (Nat × Bundle) :=
  some (c * 256 + b + 1, empty.reservePoint b)

private def summary (m : Nat) : Option (Nat × Nat) :=
  (visit m emit 0).map fun p => (p.1, p.2.avoid)

#guard summary 0 == some (0, 0)
#guard summary (bit 225 ||| bit 900) == some (0, 0)
#guard summary (bit 224 ||| bit 87 ||| bit 0 ||| bit 225) ==
  some ((1 * 256 + 88) * 256 + 225, bit 0 ||| bit 87 ||| bit 224)
#guard (visit (bit 0 ||| bit 224) (fun b c => if b == 224 then none else emit b c) 0).isNone
#guard (visit boardMask (fun b c => if b == c then some (c+1, empty) else none) 0).map
  Prod.fst == some 225
#guard scan (bit 0 ||| bit 899 ||| bit 900 ||| bit 1024) bit == bit 0 ||| bit 899
#guard project (bit 0) == 31
#guard (Bundle.mk (bit 100) (bit 0) (bit 1) (bit 2)).pull.avoid == bit 100 ||| 31

#print axioms fold_iff
#print axioms scan_iff
#print axioms accepts_iff
#print axioms meet_iff
#print axioms pull_guard_iff
#print axioms extend
#print axioms fits_clip_iff
#print axioms branches
#print axioms visit_order
#print axioms visit_explicit

end Renju.Lower.Bundle
