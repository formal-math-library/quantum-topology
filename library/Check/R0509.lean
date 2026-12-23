/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.ModularityCriterion.Statements
import Canon.TensorCat.ModularityCriterion.Proofs

example : type_of% @TensorCat.isModular_pivotalTwist_iff := @TensorCat.isModular_pivotalTwist_iff_proved
#print axioms TensorCat.isModular_pivotalTwist_iff_proved
