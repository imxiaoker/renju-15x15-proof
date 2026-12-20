import Lower.Rows
namespace Renju.Lower.Batch06
open Rows

def table : List Row := [
  ((10,104),book% "data/batch/K15-O9.bin"),
  ((164,150),book% "data/batch/O5-A5.bin"),
  ((22,141),book% "data/batch/H14-G6.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch06
