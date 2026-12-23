/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.DrinfeldCenter.Statements
import Canon.TensorCat.DrinfeldCenter.Proofs

example : type_of% @TensorCat.DrinfeldCenter.isFusion_and_isModular := @TensorCat.DrinfeldCenter.isFusion_and_isModular_proved
#print axioms TensorCat.DrinfeldCenter.isFusion_and_isModular_proved
