import Lower.Rows
namespace Renju.Lower.Batch03
open Rows

def table : List Row := [
  ((4,150),book% "data/batch/K15-O5-m.bin"),
  ((91,19),book% "data/batch/N9-K14-m.bin"),
  ((20,137),book% "data/batch/J14-M6-m.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch03
