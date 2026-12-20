import Lower.Rows
namespace Renju.Lower.Batch08
open Rows

def table : List Row := [
  ((104,10),book% "data/batch/O9-K15.bin"),
  ((44,30),book% "data/batch/O13-A13.bin"),
  ((22,106),book% "data/batch/H14-B8.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch08
