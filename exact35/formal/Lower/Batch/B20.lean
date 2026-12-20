import Lower.Rows
namespace Renju.Lower.Batch20
open Rows

def table : List Row := [
  ((103,104),book% "data/batch/N9-O9.bin"),
  ((104,210),book% "data/batch/O9-A1.bin"),
  ((118,22),book% "data/batch/N8-H14.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch20
