/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.ExtendedModularFunctor.Statements
import Canon.TensorCat.ExtendedModularFunctor.Proofs

example : type_of% @TensorCat.exists_extendedModularFunctor_of_isModular := @TensorCat.exists_extendedModularFunctor_of_isModular_proved
#print axioms TensorCat.exists_extendedModularFunctor_of_isModular_proved
