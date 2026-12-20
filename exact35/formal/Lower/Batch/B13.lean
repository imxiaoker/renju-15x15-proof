import Lower.Rows
namespace Renju.Lower.Batch13
open Rows

def table : List Row := [
  ((30,4),book% "data/batch/O13-K15-m.bin"),
  ((90,104),book% "data/batch/O9-A9-m.bin"),
  ((91,141),book% "data/batch/N9-I6-m.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch13
