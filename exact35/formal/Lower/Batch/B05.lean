import Lower.Rows
namespace Renju.Lower.Batch05
open Rows

def table : List Row := [
  ((150,4),book% "data/batch/O5-K15-m.bin"),
  ((22,147),book% "data/batch/H14-M6.bin"),
  ((76,22),book% "data/batch/N10-H14-m.bin")]

set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked

end Renju.Lower.Batch05
