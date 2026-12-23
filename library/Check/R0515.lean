/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.PrTensor.Presentation.Statements
import Canon.PrTensor.Presentation.Proofs.CompactFunctors

example : type_of% @PrTensor.exists_adjunction_of_preservesCompactObjects_and_exists_brFus_hasDuals := @PrTensor.exists_adjunction_of_preservesCompactObjects_and_exists_brFus_hasDuals_proved
#print axioms PrTensor.exists_adjunction_of_preservesCompactObjects_and_exists_brFus_hasDuals_proved
