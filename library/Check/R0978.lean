/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Topology.ThreeManifold.CollapsedIdealTriangulation.Statements
import Canon.Topology.ThreeManifold.CollapsedIdealTriangulation.Proofs

example : type_of% @Matveev.exists_idealMoves := @Matveev.exists_idealMoves_proved
#print axioms Matveev.exists_idealMoves_proved
