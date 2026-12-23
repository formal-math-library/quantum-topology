/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.Picard.CrossedExtension.Statements
import Canon.TensorCat.Picard.CrossedExtension.Proofs

example : type_of% @TensorCat.braidedGCrossedExtensions_classified := @TensorCat.braidedGCrossedExtensions_classified_proved
#print axioms TensorCat.braidedGCrossedExtensions_classified_proved
