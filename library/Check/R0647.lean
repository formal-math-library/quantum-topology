/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.Condensation.Statements
import Canon.TensorCat.Condensation.Proofs.LocalFusion

example : type_of% @TensorCat.isFusion_braided_isLocal_of_isCondensable := @TensorCat.isFusion_braided_isLocal_of_isCondensable_proved
#print axioms TensorCat.isFusion_braided_isLocal_of_isCondensable_proved
