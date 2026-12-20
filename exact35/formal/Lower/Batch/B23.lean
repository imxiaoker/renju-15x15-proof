import Lower.Rows
namespace Renju.Lower.Batch23
open Rows

def table : List Row := [
  ((90,91),book% "data/batch/O9-N9-m.bin"),
  ((210,104),book% "data/batch/O1-A9-m.bin"),
  ((22,162),book% "data/batch/H14-M5.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch23
