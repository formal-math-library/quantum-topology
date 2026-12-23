/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.Odd.EulerCharacteristic.Statements
import Canon.Khovanov.Odd.EulerCharacteristic.Proofs

example : type_of% @OddKhovanov.gradedEulerChar_eq_unnormalizedJones := @OddKhovanov.gradedEulerChar_eq_unnormalizedJones_proved
#print axioms OddKhovanov.gradedEulerChar_eq_unnormalizedJones_proved
