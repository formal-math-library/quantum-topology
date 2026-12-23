/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Bordism.OpenClosed.AssociatedAlgebra.Statements
import Canon.Bordism.OpenClosed.AssociatedAlgebra.Proofs

example : type_of% @OpenClosedTQFT.cardy_condition := @OpenClosedTQFT.cardy_condition_proved
#print axioms OpenClosedTQFT.cardy_condition_proved
