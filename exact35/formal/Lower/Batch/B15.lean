import Lower.Rows
namespace Renju.Lower.Batch15
open Rows

def table : List Row := [
  ((150,25),book% "data/batch/O5-E14-m.bin"),
  ((30,224),book% "data/batch/O13-A1-m.bin"),
  ((4,143),book% "data/batch/K15-G6-m.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch15
