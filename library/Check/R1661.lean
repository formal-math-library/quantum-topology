/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.InstantonFloer.Admissible.KnotHomology.Statements
import Canon.InstantonFloer.Admissible.KnotHomology.Proofs.EulerCharacteristic

example : type_of% @InstantonFloer.Admissible.KnotData.khiEuler_eq_alexander := @InstantonFloer.Admissible.KnotData.khiEuler_eq_alexander_proved
#print axioms InstantonFloer.Admissible.KnotData.khiEuler_eq_alexander_proved
