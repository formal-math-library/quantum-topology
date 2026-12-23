/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.Picard.LiftedExtension.Statements
import Canon.TensorCat.Picard.LiftedExtension.Proofs

example : type_of% @TensorCat.braidedGCrossedExtension_obstructions := @TensorCat.braidedGCrossedExtension_obstructions_proved
#print axioms TensorCat.braidedGCrossedExtension_obstructions_proved
