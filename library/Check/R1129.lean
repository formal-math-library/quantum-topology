/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.GappedBoundary.Statements
import Canon.TensorCat.GappedBoundary.Proofs.Classification

example : type_of% @TensorCat.fullCentre_classifies_moduleCategories := @TensorCat.fullCentre_classifies_moduleCategories_proved
#print axioms TensorCat.fullCentre_classifies_moduleCategories_proved
