/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Yamada.Statements
import Canon.Braid.Yamada.Proofs

example : type_of% @Braid.seifertCircles_of_isClosedBraidDiagram := @Braid.seifertCircles_of_isClosedBraidDiagram_proved
#print axioms Braid.seifertCircles_of_isClosedBraidDiagram_proved
