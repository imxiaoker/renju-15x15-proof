import Lower.Rows
namespace Renju.Lower.Batch10
open Rows

def table : List Row := [
  ((10,44),book% "data/batch/K15-O13.bin"),
  ((224,30),book% "data/batch/O1-A13.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch10
