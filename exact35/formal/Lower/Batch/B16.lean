import Lower.Rows
namespace Renju.Lower.Batch16
open Rows

def table : List Row := [
  ((148,164),book% "data/batch/N6-O5.bin"),
  ((164,210),book% "data/batch/O5-A1.bin"),
  ((26,143),book% "data/batch/L14-I6.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch16
