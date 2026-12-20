import Lower.Batch.B00
import Lower.Batch.B01
import Lower.Batch.B02
import Lower.Batch.B03
import Lower.Batch.B04
import Lower.Batch.B05
import Lower.Batch.B06
import Lower.Batch.B07
import Lower.Batch.B08
import Lower.Batch.B09
import Lower.Batch.B10
import Lower.Batch.B11
import Lower.Batch.B12
import Lower.Batch.B13
import Lower.Batch.B14
import Lower.Batch.B15
import Lower.Batch.B16
import Lower.Batch.B17
import Lower.Batch.B18
import Lower.Batch.B19
import Lower.Batch.B20
import Lower.Batch.B21
import Lower.Batch.B22
import Lower.Batch.B23
import Lower.Median

namespace Renju.Lower
open Rows

theorem medianSolved : AllSolved [(103,148)] := by
  intro x hx
  have z : x = (103,148) := by simpa using hx
  subst x
  have hb : valid (103,148) = true := by native_decide
  simp only [valid,Bool.and_eq_true] at hb
  exact ⟨free_iff.mp hb.1,free_iff.mp hb.2,Median.through33⟩

def doneKeys : List Key :=
  Batch00.keys ++ (
  Batch01.keys ++ (
  Batch02.keys ++ (
  Batch03.keys ++ (
  Batch04.keys ++ (
  Batch05.keys ++ (
  Batch06.keys ++ (
  Batch07.keys ++ (
  Batch08.keys ++ (
  Batch09.keys ++ (
  Batch10.keys ++ (
  Batch11.keys ++ (
  Batch12.keys ++ (
  Batch13.keys ++ (
  Batch14.keys ++ (
  Batch15.keys ++ (
  Batch16.keys ++ (
  Batch17.keys ++ (
  Batch18.keys ++ (
  Batch19.keys ++ (
  Batch20.keys ++ (
  Batch21.keys ++ (
  Batch22.keys ++ (
  Batch23.keys ++ (
  [(103,148)]))))))))))))))))))))))))

theorem done : AllSolved doneKeys :=
  Rows.append Batch00.verified (
    Rows.append Batch01.verified (
    Rows.append Batch02.verified (
    Rows.append Batch03.verified (
    Rows.append Batch04.verified (
    Rows.append Batch05.verified (
    Rows.append Batch06.verified (
    Rows.append Batch07.verified (
    Rows.append Batch08.verified (
    Rows.append Batch09.verified (
    Rows.append Batch10.verified (
    Rows.append Batch11.verified (
    Rows.append Batch12.verified (
    Rows.append Batch13.verified (
    Rows.append Batch14.verified (
    Rows.append Batch15.verified (
    Rows.append Batch16.verified (
    Rows.append Batch17.verified (
    Rows.append Batch18.verified (
    Rows.append Batch19.verified (
    Rows.append Batch20.verified (
    Rows.append Batch21.verified (
    Rows.append Batch22.verified (
    Rows.append Batch23.verified (
    medianSolved))))))))))))))))))))))))

theorem keyCount : doneKeys.length = 71 ∧ doneKeys.Nodup := by native_decide

theorem lowerFromRemaining
    (todo : ∀ b, Vacant B2 W2 b → ∀ e, Vacant (B4 b) (W4 b) e →
      (b,e) ∉ doneKeys → Holds 14 (B6 b e) (W6 b e))
    {d : Nat} (hd : d < 35) : ¬ Game.WinWithin d .black 0 0 :=
  lowerFromSix (Rows.remaining done todo) hd

end Renju.Lower
