import Lower.Rows
namespace Renju.Lower.Batch19
open Rows

def table : List Row := [
  ((150,136),book% "data/batch/O5-N6-m.bin"),
  ((210,164),book% "data/batch/O1-A5-m.bin"),
  ((4,141),book% "data/batch/K15-I6-m.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch19
