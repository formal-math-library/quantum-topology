/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.SymmetricFunction.TopologicalVertex.Statements
import Canon.SymmetricFunction.TopologicalVertex.Proofs.HopfLink

example : type_of% @TopologicalVertex.vertex_eq_hopfLinkW := @TopologicalVertex.vertex_eq_hopfLinkW_proved
#print axioms TopologicalVertex.vertex_eq_hopfLinkW_proved
