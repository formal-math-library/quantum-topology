/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.ThreadedDiagram.Statements
import Canon.Skein.ThreadedDiagram.Proofs

example : type_of% @Skein.exists_basis_skein_threadedDiagram := @Skein.exists_basis_skein_threadedDiagram_proved
#print axioms Skein.exists_basis_skein_threadedDiagram_proved
