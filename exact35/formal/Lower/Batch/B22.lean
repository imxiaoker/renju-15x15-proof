import Lower.Rows
namespace Renju.Lower.Batch22
open Rows

def table : List Row := [
  ((104,103),book% "data/batch/O9-N9.bin"),
  ((224,90),book% "data/batch/O1-A9.bin"),
  ((22,152),book% "data/batch/H14-C5.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch22
