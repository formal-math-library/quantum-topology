/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ModularExtension.MinimalClasses.Statements
import Canon.ModularExtension.MinimalClasses.Proofs

example : type_of% @TensorCat.minimalMext_sVec_addCyclic_sixteen := @TensorCat.minimalMext_sVec_addCyclic_sixteen_proved
#print axioms TensorCat.minimalMext_sVec_addCyclic_sixteen_proved
