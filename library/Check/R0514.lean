/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.PrTensor.Presentation.Statements
import Canon.PrTensor.Presentation.Proofs

example : type_of% @PrTensor.exists_isBrFus_and_brFus_hasDuals := @PrTensor.exists_isBrFus_and_brFus_hasDuals_proved
#print axioms PrTensor.exists_isBrFus_and_brFus_hasDuals_proved
