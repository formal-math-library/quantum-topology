/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Bordism.OpenClosed.AssociatedAlgebra.Statements
import Canon.Bordism.OpenClosed.AssociatedAlgebra.Proofs

example : type_of% @OpenClosedTQFT.reconstruction := @OpenClosedTQFT.reconstruction_proved
#print axioms OpenClosedTQFT.reconstruction_proved
