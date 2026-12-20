import Lower.Rows
namespace Renju.Lower.Batch04
open Rows

def table : List Row := [
  ((164,10),book% "data/batch/O5-K15.bin"),
  ((22,137),book% "data/batch/H14-C6.bin"),
  ((88,22),book% "data/batch/N10-H14.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch04
