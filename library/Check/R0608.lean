/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.PointedBraided.Statements
import Canon.TensorCat.PointedBraided.Proofs.NonDegeneracy

example : type_of% @TensorCat.hasTrivialMugerCenter_iff_polarNondegenerate := @TensorCat.hasTrivialMugerCenter_iff_polarNondegenerate_proved
#print axioms TensorCat.hasTrivialMugerCenter_iff_polarNondegenerate_proved
