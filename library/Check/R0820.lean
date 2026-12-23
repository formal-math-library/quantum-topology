/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.PuncturedTriangulation.Statements
import Canon.Surface.PuncturedTriangulation.Proofs

example : type_of% @Surface.PuncturedIdealTriangulation.card_edges := @Surface.PuncturedIdealTriangulation.card_edges_proved
#print axioms Surface.PuncturedIdealTriangulation.card_edges_proved
