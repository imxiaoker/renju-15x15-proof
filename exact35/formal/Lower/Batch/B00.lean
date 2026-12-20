import Lower.Rows
namespace Renju.Lower.Batch00
open Rows

def table : List Row := [
  ((223,58),book% "data/batch/N1-N12.bin"),
  ((22,167),book% "data/batch/H14-C4.bin"),
  ((22,76),book% "data/batch/H14-B10.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch00
