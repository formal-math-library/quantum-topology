/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.EulerCharacteristic.Statements
import Canon.Khovanov.EulerCharacteristic.Proofs

example : type_of% @KhovanovB.gradedEulerChar_eq_jones := @KhovanovB.gradedEulerChar_eq_jones_proved
#print axioms KhovanovB.gradedEulerChar_eq_jones_proved
