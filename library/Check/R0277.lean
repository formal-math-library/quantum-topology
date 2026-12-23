/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Grid.MinusHomology.Statements
import Canon.Grid.MinusHomology.Proofs

example : type_of% @Grid.Diagram.minusHomology_addEquiv_of_presentsAt := @Grid.Diagram.minusHomology_addEquiv_of_presentsAt_proved
#print axioms Grid.Diagram.minusHomology_addEquiv_of_presentsAt_proved
