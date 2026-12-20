import Lower.Rows
namespace Renju.Lower.Batch07
open Rows

def table : List Row := [
  ((4,90),book% "data/batch/K15-O9-m.bin"),
  ((150,164),book% "data/batch/O5-A5-m.bin"),
  ((22,143),book% "data/batch/H14-I6.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch07
