/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.GradedExtension.Statements
import Canon.TensorCat.GradedExtension.Proofs.Classification

example : type_of% @TensorCat.gradedExtension_classification := @TensorCat.gradedExtension_classification_proved
#print axioms TensorCat.gradedExtension_classification_proved
