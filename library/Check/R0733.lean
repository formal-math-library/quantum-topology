/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.Unitary.CStarTensor.Statements
import Canon.TensorCat.Unitary.CStarTensor.Proofs

example : type_of% @TensorCat.semisimpleCStarTensor_polarDecomposition := @TensorCat.semisimpleCStarTensor_polarDecomposition_proved
#print axioms TensorCat.semisimpleCStarTensor_polarDecomposition_proved
