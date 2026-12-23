/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.Gauging.DeEquivariantization.Statements
import Canon.TensorCat.Gauging.DeEquivariantization.Proofs

example : type_of% @TensorCat.deEquivariantization_braidedGCrossed := @TensorCat.deEquivariantization_braidedGCrossed_proved
#print axioms TensorCat.deEquivariantization_braidedGCrossed_proved
