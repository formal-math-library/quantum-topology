/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.ModularityCriterion.Statements
import Canon.TensorCat.ModularityCriterion.Proofs

example : type_of% @TensorCat.hasTrivialMugerCenter_iff_isModular := @TensorCat.hasTrivialMugerCenter_iff_isModular_proved
#print axioms TensorCat.hasTrivialMugerCenter_iff_isModular_proved
