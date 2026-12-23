/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KnotFloer.EulerCharacteristic.Statements
import Canon.KnotFloer.EulerCharacteristic.Proofs

example : type_of% @KnotFloer.gradedEulerChar_hatHomology := @KnotFloer.gradedEulerChar_hatHomology_proved
#print axioms KnotFloer.gradedEulerChar_hatHomology_proved
