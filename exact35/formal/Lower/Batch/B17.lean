import Lower.Rows
namespace Renju.Lower.Batch17
open Rows

def table : List Row := [
  ((136,150),book% "data/batch/N6-O5-m.bin"),
  ((150,224),book% "data/batch/O5-A1-m.bin"),
  ((18,141),book% "data/batch/L14-I6-m.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch17
