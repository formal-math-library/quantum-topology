/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Grid.EulerCharacteristic.Statements
import Canon.Grid.EulerCharacteristic.Proofs

example : type_of% @Grid.Diagram.exists_gradedEulerChar_gridHomology_eq_symmetrizedAlexander := @Grid.Diagram.exists_gradedEulerChar_gridHomology_eq_symmetrizedAlexander_proved
#print axioms Grid.Diagram.exists_gradedEulerChar_gridHomology_eq_symmetrizedAlexander_proved
