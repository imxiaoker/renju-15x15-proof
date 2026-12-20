import Lower.Rows
namespace Renju.Lower.Batch12
open Rows

def table : List Row := [
  ((44,10),book% "data/batch/O13-K15.bin"),
  ((104,90),book% "data/batch/O9-A9.bin"),
  ((103,143),book% "data/batch/N9-I6.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch12
