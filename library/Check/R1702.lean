/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.SymmetricFunction.TopologicalVertex.Statements
import Canon.SymmetricFunction.TopologicalVertex.Proofs.Cyclic

example : type_of% @TopologicalVertex.vertexSeries_cyclic := @TopologicalVertex.vertexSeries_cyclic_proved
#print axioms TopologicalVertex.vertexSeries_cyclic_proved
