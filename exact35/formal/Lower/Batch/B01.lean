import Lower.Rows
namespace Renju.Lower.Batch01
open Rows

def table : List Row := [
  ((211,46),book% "data/batch/N1-N12-m.bin"),
  ((22,177),book% "data/batch/H14-M4.bin"),
  ((22,88),book% "data/batch/H14-N10.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch01
