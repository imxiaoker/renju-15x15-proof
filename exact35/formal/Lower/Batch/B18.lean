import Lower.Rows
namespace Renju.Lower.Batch18
open Rows

def table : List Row := [
  ((164,148),book% "data/batch/O5-N6.bin"),
  ((224,150),book% "data/batch/O1-A5.bin"),
  ((10,143),book% "data/batch/K15-I6.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch18
