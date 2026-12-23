/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.DrinfeldCenterFactorization.Statements
import Canon.TensorCat.DrinfeldCenterFactorization.Proofs

example : type_of% @TensorCat.isDeligneProduct_drinfeldCenter_of_isModular := @TensorCat.isDeligneProduct_drinfeldCenter_of_isModular_proved
#print axioms TensorCat.isDeligneProduct_drinfeldCenter_of_isModular_proved
