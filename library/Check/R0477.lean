/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.ModularLift.Statements
import Canon.TensorCat.ModularLift.Proofs

example : type_of% @TensorCat.lift_modularRep_congruence := @TensorCat.lift_modularRep_congruence_proved
#print axioms TensorCat.lift_modularRep_congruence_proved
