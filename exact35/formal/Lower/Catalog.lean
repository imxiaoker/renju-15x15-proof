import Lower.DirectParts

/-!
Each entry lists a goal, its dependencies and a byte range. `DirectParts` checks each
segment. `Parts.rows` combines the checked segments at the required roots.
-/
namespace Renju.Lower.Catalog

def num (data : ByteArray) (offset : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => num data offset j * 256 + (data[offset+j]?.getD 0).toNat

def goal (data : ByteArray) (pos : Nat) : Leaves.Goal :=
  (num data pos 1,num data (pos+1) 29,num data (pos+30) 29)

def item (data : ByteArray) (i : Nat) : Parts.Job :=
  let start := 4 + 75*i
  let c := num data (start+59) 4
  let d := num data (start+63) 4
  let addr := num data (start+67) 4
  let count := min (num data (start+71) 4) (data.size/59)
  let deps := (List.range count).map fun j => goal data (addr + 59*j)
  ⟨goal data start,deps,c,d⟩

def jobs (data : ByteArray) : List Parts.Job :=
  (List.range (min (num data 0 4) (data.size/75))).map (item data)

end Renju.Lower.Catalog
