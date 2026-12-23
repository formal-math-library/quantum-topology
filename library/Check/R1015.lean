/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.ModuleClassification.Statements
import Canon.TensorCat.ModuleClassification.Proofs.FusionGraph

example : type_of% @TensorCat.isADEDiagram_fusionGraph_classification := @TensorCat.isADEDiagram_fusionGraph_classification_proved
#print axioms TensorCat.isADEDiagram_fusionGraph_classification_proved
