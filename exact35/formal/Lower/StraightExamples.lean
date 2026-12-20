import Lower.StraightBits

/-! Small sanity checks at board edges, on crossing fours, and on
an existing White win that forces just one Black reply. -/
namespace Renju.Lower.Straight.Examples
open Geometry

private def stones (xs : List Nat) : Nat :=
  xs.foldl (fun B b => B ||| bit b) 0

def straightFourTests : Bool :=
  let triple := stones [110,111,113]
  let cross := stones [110,111,114,82,97,142]
  let branch := stones [110,111,113,82,97,142]
  let white := stones [30,31,32,33]
  !(quick triple 0) && !(finish triple 0) &&
  quick triple (bit 109) && quick triple (bit 114) && quick (triple ||| bit 108) 0 &&
  quick (stones [0,1,2]) 0 && quick (stones [13,14,15]) 0 &&
  (danger triple 0 &&& free triple 0 == bit 112) &&
  (danger (stones [82,97,127]) 0 &&& free (stones [82,97,127]) 0 == bit 112) &&
  (danger (stones [84,98,126]) 0 &&& free (stones [84,98,126]) 0 == bit 112) &&
  (danger (stones [80,96,128]) 0 &&& free (stones [80,96,128]) 0 == bit 112) &&
  foul (cross ||| bit 112) 0 112 && quick cross 0 &&
  !(quick branch 0) && finish branch 0 &&
  forced triple white 34 && !(forced triple white 112) &&
  !(quick (stones [110,111,112,113]) 0) && !(quick (bit 225) 0) &&
  !(quick triple triple) && !(quick 0 boardMask)

end Renju.Lower.Straight.Examples
