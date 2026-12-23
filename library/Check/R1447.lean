/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.FRS.Statements
import Canon.TensorCat.FRS.Proofs.Morita

example : type_of% @TensorCat.inductionMultiplicity_eq_of_isBimoduleMoritaEquivalent := @TensorCat.inductionMultiplicity_eq_of_isBimoduleMoritaEquivalent_proved
#print axioms TensorCat.inductionMultiplicity_eq_of_isBimoduleMoritaEquivalent_proved
