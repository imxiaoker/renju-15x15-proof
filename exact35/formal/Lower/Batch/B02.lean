import Lower.Rows
namespace Renju.Lower.Batch02
open Rows

def table : List Row := [
  ((10,164),book% "data/batch/K15-O5.bin"),
  ((103,25),book% "data/batch/N9-K14.bin"),
  ((24,147),book% "data/batch/J14-M6.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch02
