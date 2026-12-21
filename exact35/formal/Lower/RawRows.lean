import Lower.H35
import Lower.SymmetryCoverage

namespace Renju.Lower.RawRows
open Rows

/-- Point indices for Black at plies 3 and 5, followed by the start and end offsets of the
segment. -/
abbrev Entry := Key × Nat × Nat

def accept (data : ByteArray) (x : Entry) : Bool :=
  Stream.check data 14 (B6 x.1.1 x.1.2) (W6 x.1.1 x.1.2) x.2.1 x.2.2

theorem verified {data : ByteArray} {rows : List Entry}
    (h : rows.all (accept data) = true) : D4.Verified 14 (rows.map Prod.fst) := by
  intro x hx
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
  exact Stream.check_sound (List.all_eq_true.mp h r hr)

end Renju.Lower.RawRows
