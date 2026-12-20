import Lower.Local01.All
import Proofs.SolidI15.All
import Proofs.SolidI14.All
import Proofs.SolidK14.All
import Proofs.SolidH13.All
import Proofs.SolidI13.All
import Proofs.SolidJ13.All
import Proofs.SolidK13.All
import Proofs.SolidL13.All
import Proofs.SolidN13.All
import Proofs.SolidH12.All
import Proofs.SolidI12.All
import Proofs.SolidJ12.All
import Proofs.SolidK12.All
import Proofs.SolidL12.All
import Proofs.SolidM12.All
import Proofs.SolidN12.All
import Proofs.SolidO12.All
import Proofs.SolidH11.All
import Proofs.SolidI11.All
import Proofs.SolidJ11.All
import Proofs.SolidK11.All
import Proofs.SolidL11.All
import Proofs.SolidM11.All
import Proofs.SolidN11.All
import Proofs.SolidO11.All
import Proofs.SolidH10.All
import Proofs.SolidI10.All
import Proofs.SolidJ10.All
import Proofs.SolidK10.All
import Proofs.SolidL10.All
import Proofs.SolidM10.All
import Proofs.SolidO10.All
import Proofs.SolidI9.All
import Proofs.SolidJ9.All
import Proofs.SolidK9.All
import Proofs.SolidL9.All
import Proofs.SolidM9.All
import Proofs.SolidI8.All
import Proofs.SolidJ8.All
import Proofs.SolidK8.All
import Proofs.SolidL8.All
import Proofs.SolidM8.All
import Proofs.SolidH7.All
import Proofs.SolidI7.All
import Proofs.SolidJ7.All
import Proofs.SolidK7.All
import Proofs.SolidL7.All
import Proofs.SolidM7.All
import Proofs.SolidN7.All
import Proofs.SolidH6.All
import Proofs.SolidI6.All
import Proofs.SolidJ6.All
import Proofs.SolidK6.All
import Proofs.SolidL6.All
import Proofs.SolidM6.All
import Proofs.SolidO6.All
import Proofs.SolidH5.All
import Proofs.SolidI5.All
import Proofs.SolidJ5.All
import Proofs.SolidK5.All
import Proofs.SolidL5.All
import Proofs.SolidM5.All
import Proofs.SolidN5.All
import Proofs.SolidH4.All
import Proofs.SolidI4.All
import Proofs.SolidJ4.All
import Proofs.SolidK4.All
import Proofs.SolidL4.All
import Proofs.SolidM4.All
import Proofs.SolidN4.All
import Proofs.SolidO4.All
import Proofs.SolidH3.All
import Proofs.SolidI3.All
import Proofs.SolidJ3.All
import Proofs.SolidK3.All
import Proofs.SolidL3.All
import Proofs.SolidM3.All
import Proofs.SolidN3.All
import Proofs.SolidI2.All
import Proofs.SolidJ2.All
import Proofs.SolidK2.All
import Proofs.SolidL2.All
import Proofs.SolidM2.All
import Proofs.SolidN2.All
import Proofs.SolidO2.All
import Proofs.SolidI1.All
import Proofs.SolidJ1.All
import Proofs.SolidK1.All
import Proofs.SolidL1.All
namespace Renju.Lower.Solutions
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def selected : List Rows.Key := Local01.All.selected ++ ((((((SolidI15.keys ++ SolidI14.keys) ++ (SolidK14.keys ++ (SolidH13.keys ++ SolidI13.keys))) ++ ((SolidJ13.keys ++ (SolidK13.keys ++ SolidL13.keys)) ++ (SolidN13.keys ++ (SolidH12.keys ++ SolidI12.keys)))) ++ (((SolidJ12.keys ++ SolidK12.keys) ++ (SolidL12.keys ++ (SolidM12.keys ++ SolidN12.keys))) ++ ((SolidO12.keys ++ (SolidH11.keys ++ SolidI11.keys)) ++ (SolidJ11.keys ++ (SolidK11.keys ++ SolidL11.keys))))) ++ ((((SolidM11.keys ++ SolidN11.keys) ++ (SolidO11.keys ++ (SolidH10.keys ++ SolidI10.keys))) ++ ((SolidJ10.keys ++ (SolidK10.keys ++ SolidL10.keys)) ++ (SolidM10.keys ++ (SolidO10.keys ++ SolidI9.keys)))) ++ (((SolidJ9.keys ++ SolidK9.keys) ++ (SolidL9.keys ++ (SolidM9.keys ++ SolidI8.keys))) ++ ((SolidJ8.keys ++ (SolidK8.keys ++ SolidL8.keys)) ++ (SolidM8.keys ++ (SolidH7.keys ++ SolidI7.keys)))))) ++ (((((SolidJ7.keys ++ SolidK7.keys) ++ (SolidL7.keys ++ (SolidM7.keys ++ SolidN7.keys))) ++ ((SolidH6.keys ++ (SolidI6.keys ++ SolidJ6.keys)) ++ (SolidK6.keys ++ (SolidL6.keys ++ SolidM6.keys)))) ++ (((SolidO6.keys ++ SolidH5.keys) ++ (SolidI5.keys ++ (SolidJ5.keys ++ SolidK5.keys))) ++ ((SolidL5.keys ++ (SolidM5.keys ++ SolidN5.keys)) ++ (SolidH4.keys ++ (SolidI4.keys ++ SolidJ4.keys))))) ++ ((((SolidK4.keys ++ SolidL4.keys) ++ (SolidM4.keys ++ (SolidN4.keys ++ SolidO4.keys))) ++ ((SolidH3.keys ++ (SolidI3.keys ++ SolidJ3.keys)) ++ (SolidK3.keys ++ (SolidL3.keys ++ SolidM3.keys)))) ++ (((SolidN3.keys ++ (SolidI2.keys ++ SolidJ2.keys)) ++ (SolidK2.keys ++ (SolidL2.keys ++ SolidM2.keys))) ++ ((SolidN2.keys ++ (SolidO2.keys ++ SolidI1.keys)) ++ (SolidJ1.keys ++ (SolidK1.keys ++ SolidL1.keys)))))))

theorem checked : D4.Verified 14 selected :=
  D4.append Local01.All.checked (D4.append (D4.append (D4.append (D4.append (D4.append (D4.append SolidI15.done SolidI14.done) (D4.append SolidK14.done (D4.append SolidH13.done SolidI13.done))) (D4.append (D4.append SolidJ13.done (D4.append SolidK13.done SolidL13.done)) (D4.append SolidN13.done (D4.append SolidH12.done SolidI12.done)))) (D4.append (D4.append (D4.append SolidJ12.done SolidK12.done) (D4.append SolidL12.done (D4.append SolidM12.done SolidN12.done))) (D4.append (D4.append SolidO12.done (D4.append SolidH11.done SolidI11.done)) (D4.append SolidJ11.done (D4.append SolidK11.done SolidL11.done))))) (D4.append (D4.append (D4.append (D4.append SolidM11.done SolidN11.done) (D4.append SolidO11.done (D4.append SolidH10.done SolidI10.done))) (D4.append (D4.append SolidJ10.done (D4.append SolidK10.done SolidL10.done)) (D4.append SolidM10.done (D4.append SolidO10.done SolidI9.done)))) (D4.append (D4.append (D4.append SolidJ9.done SolidK9.done) (D4.append SolidL9.done (D4.append SolidM9.done SolidI8.done))) (D4.append (D4.append SolidJ8.done (D4.append SolidK8.done SolidL8.done)) (D4.append SolidM8.done (D4.append SolidH7.done SolidI7.done)))))) (D4.append (D4.append (D4.append (D4.append (D4.append SolidJ7.done SolidK7.done) (D4.append SolidL7.done (D4.append SolidM7.done SolidN7.done))) (D4.append (D4.append SolidH6.done (D4.append SolidI6.done SolidJ6.done)) (D4.append SolidK6.done (D4.append SolidL6.done SolidM6.done)))) (D4.append (D4.append (D4.append SolidO6.done SolidH5.done) (D4.append SolidI5.done (D4.append SolidJ5.done SolidK5.done))) (D4.append (D4.append SolidL5.done (D4.append SolidM5.done SolidN5.done)) (D4.append SolidH4.done (D4.append SolidI4.done SolidJ4.done))))) (D4.append (D4.append (D4.append (D4.append SolidK4.done SolidL4.done) (D4.append SolidM4.done (D4.append SolidN4.done SolidO4.done))) (D4.append (D4.append SolidH3.done (D4.append SolidI3.done SolidJ3.done)) (D4.append SolidK3.done (D4.append SolidL3.done SolidM3.done)))) (D4.append (D4.append (D4.append SolidN3.done (D4.append SolidI2.done SolidJ2.done)) (D4.append SolidK2.done (D4.append SolidL2.done SolidM2.done))) (D4.append (D4.append SolidN2.done (D4.append SolidO2.done SolidI1.done)) (D4.append SolidJ1.done (D4.append SolidK1.done SolidL1.done)))))))

theorem actual : Rows.AllSolved (D4.expanded selected) := D4.expanded_rows checked

theorem counts :
    selected.length = 17664 ∧
    (D4.signatures selected).size = 17664 ∧
    (D4.expanded selected).length = 49283 ∧
    (D4.uncovered selected).length = 0 := by native_decide

theorem complete : D4.complete selected = true := by native_decide

theorem defended : Holds 16 B2 W2 :=
  representativeOpenings (D4.representatives checked complete)

end Renju.Lower.Solutions
