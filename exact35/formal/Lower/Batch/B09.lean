import Lower.Rows
namespace Renju.Lower.Batch09
open Rows

def table : List Row := [
  ((90,4),book% "data/batch/O9-K15-m.bin"),
  ((30,44),book% "data/batch/O13-A13-m.bin"),
  ((22,118),book% "data/batch/H14-N8.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch09
