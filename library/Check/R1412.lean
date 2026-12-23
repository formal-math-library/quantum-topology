/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.Suspension.Statements
import Canon.TensorCat.Suspension.Proofs

example : type_of% @TensorCat.exists_isFusionTwoCategory_suspension := @TensorCat.exists_isFusionTwoCategory_suspension_proved
#print axioms TensorCat.exists_isFusionTwoCategory_suspension_proved
