/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.ModuleClassification.Statements
import Canon.TensorCat.ModuleClassification.Proofs.RigidAlgebra

example : type_of% @TensorCat.isADEDiagram_rigidAlgebra_classification := @TensorCat.isADEDiagram_rigidAlgebra_classification_proved
#print axioms TensorCat.isADEDiagram_rigidAlgebra_classification_proved
