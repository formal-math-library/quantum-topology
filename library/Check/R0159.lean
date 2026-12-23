/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.SolvableProperties.Statements
import Canon.TensorCat.SolvableProperties.Proofs

example : type_of% @TensorCat.isSolvable_properties := @TensorCat.isSolvable_properties_proved
#print axioms TensorCat.isSolvable_properties_proved
