import Lower.Rows
namespace Renju.Lower.Batch14
open Rows

def table : List Row := [
  ((164,19),book% "data/batch/O5-E14.bin"),
  ((44,210),book% "data/batch/O13-A1.bin"),
  ((10,141),book% "data/batch/K15-G6.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch14
