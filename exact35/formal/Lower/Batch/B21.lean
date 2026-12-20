import Lower.Rows
namespace Renju.Lower.Batch21
open Rows

def table : List Row := [
  ((91,90),book% "data/batch/N9-O9-m.bin"),
  ((90,224),book% "data/batch/O9-A1-m.bin"),
  ((106,22),book% "data/batch/N8-H14-m.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch21
