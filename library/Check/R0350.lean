/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.KnotDiagram.Statements
import Canon.Manifold3.KnotDiagram.Proofs

example : type_of% @Manifold3.exists_isNiceDiagram := @Manifold3.exists_isNiceDiagram_proved
#print axioms Manifold3.exists_isNiceDiagram_proved
