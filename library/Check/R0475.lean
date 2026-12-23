/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.ModularUnitary.Statements
import Canon.TensorCat.ModularUnitary.Proofs

example : type_of% @TensorCat.sMatrix_tMatrix_unitary := @TensorCat.sMatrix_tMatrix_unitary_proved
#print axioms TensorCat.sMatrix_tMatrix_unitary_proved
