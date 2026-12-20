import Lower.SymmetryAxes

/-! Reflection in the H file, specialized to the fixed H8 H9 opening. -/
namespace Renju.Lower
open FoulSpec

abbrev Mirror := Reflected .files

namespace Mirror
variable {B C W U : Nat}

theorem symm (h : Mirror B C) : Mirror C B := Reflected.symm h

theorem single (p : Nat) : Mirror (bit p) (bit (reflect p)) :=
  Reflected.single .files p

theorem union (h : Mirror B C) (g : Mirror W U) : Mirror (B ||| W) (C ||| U) :=
  Reflected.union h g

theorem place (h : Mirror B C) (p : Nat) : Mirror (B ||| bit p) (C ||| bit (reflect p)) :=
  Reflected.place h p

theorem vacant (h : Mirror B C) (g : Mirror W U) {p : Nat} :
    Vacant B W p ↔ Vacant C U (reflect p) := Reflected.vacant h g

theorem win (h : Mirror B C) (b : Nat) : Win B b ↔ Win C (reflect b) := Reflected.win h b

theorem wins_eq (h : Mirror B C) (b : Nat) :
    (wins B).testBit b = (wins C).testBit (reflect b) := Reflected.wins_eq h b

theorem white_eq (h : Mirror W U) (w : Nat) : whiteWin W w = whiteWin U (reflect w) :=
  Reflected.white_eq h w

theorem bounded {q : Nat} (hb : B < 2^225) (hq : q < 225) : B ||| bit q < 2^225 :=
  Reflected.bounded hb hq

theorem foul_iff (h : Mirror B C) (g : Mirror W U) (hb : B < 2^225)
    (hc : C < 2^225) (b : Nat) : Foul B W b ↔ Foul C U (reflect b) :=
  Reflected.foul_iff h g hb hc b

theorem foul_eq (h : Mirror B C) (g : Mirror W U) (hb : B < 2^225)
    (hc : C < 2^225) {b : Nat} (ok : b < 225) :
    foul B W b = foul C U (reflect b) := Reflected.foul_eq h g hb hc ok

theorem width (h : Mirror B C) (hb : B < 2^225) : C < 2^225 := Reflected.width h hb

theorem holds (h : Mirror B C) (g : Mirror W U) (hb : B < 2^225)
    (hc : C < 2^225) {k : Nat} (safe : Holds k B W) : Holds k C U :=
  Reflected.holds h g hb hc safe

theorem holds_iff (h : Mirror B C) (g : Mirror W U) (hb : B < 2^225)
    (hc : C < 2^225) (k : Nat) : Holds k B W ↔ Holds k C U :=
  Reflected.holds_iff h g hb hc k

end Mirror
end Renju.Lower
