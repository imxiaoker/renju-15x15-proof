import Cases.Backend
import Cases.A15

/-!
Small regression tests. Every mutation is in memory. These tests are not
premises of either upper-bound theorem, and never rewrite a book.
-/
open Renju

private def expect (label : String) (b : Bool) : IO Unit := do
  unless b do throw (IO.userError ("test failed: " ++ label))
  IO.println ("PASS " ++ label)

private def reject (label : String) (bytes : ByteArray) (turn w : Nat) : IO Unit :=
  expect label (!check bytes turn w && !quickCheck bytes turn w)

def main : IO Unit := do
  let c := Cases.A15.cert
  reject "empty book" ByteArray.empty 0 0
  reject "White on the center" c 0 112
  reject "White outside the board" c 0 225
  reject "Black on the center twice" (c.set! 1 112) 0 0
  reject "Black on White" (c.set! 1 0) 0 0
  reject "Black outside the board" (c.set! 1 255) 0 0
  reject "all White 4 exceptions removed" (c.set! 2 0) 0 0
  reject "first exception points to the root" (((c.set! 7 1).set! 8 0).set! 9 0) 0 0
  reject "first exception points outside the book" (((c.set! 7 255).set! 8 255).set! 9 255) 0 0
  reject "truncated first record" (c.extract 0 7) 0 0
  expect "no budget" (!visit (mkBook c 0) 0 1 center (bit 0) 0)
  let W := bit 105 ||| bit 106 ||| bit 107 ||| bit 108
  expect "White can win now" (whiteWin W 109 && !quiet 0 W 0)
  expect "White threat with variable stone" (!quiet 0 (W ^^^ bit 106) (bit 106 ||| bit 204))
  expect "White overline wins" (whiteWin (W ||| bit 110) 109)
  expect "Black overline forbidden" (!(wins (W ||| bit 110)).testBit 109 &&
    foul (W ||| bit 109 ||| bit 110) 0 109)
  expect "five cannot wrap a row" (!whiteWin (bit 13 ||| bit 14 ||| bit 15 ||| bit 16) 17)
  let F := bit 10 ||| bit 12
  expect "immediate win can be blocked" (!finish F (bit 10) (bit 12))
  expect "one of three winning points survives" (finish (F ||| bit 13) (bit 10) (bit 12))
