/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.GCentre.Statements
import Canon.TensorCat.GCentre.Proofs

example : type_of% @TensorCat.gCentre_isGModular := @TensorCat.gCentre_isGModular_proved
#print axioms TensorCat.gCentre_isGModular_proved
