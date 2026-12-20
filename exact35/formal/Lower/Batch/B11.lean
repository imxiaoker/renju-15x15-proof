import Lower.Rows
namespace Renju.Lower.Batch11
open Rows

def table : List Row := [
  ((4,30),book% "data/batch/K15-O13-m.bin"),
  ((210,44),book% "data/batch/O1-A13-m.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch11
