/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.NondegenerateFactorization.Statements
import Canon.TensorCat.NondegenerateFactorization.Proofs

example : type_of% @TensorCat.isDeligneProduct_tensor_centralizer_of_isNondegenerate := @TensorCat.isDeligneProduct_tensor_centralizer_of_isNondegenerate_proved
#print axioms TensorCat.isDeligneProduct_tensor_centralizer_of_isNondegenerate_proved
