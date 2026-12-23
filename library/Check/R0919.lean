/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ChordDiagram.DrinfeldKohno.Statements
import Canon.ChordDiagram.DrinfeldKohno.Proofs

example : type_of% @ChordDiagram.DrinfeldKohnoLieAlgebra.existsUnique_lieHom := @ChordDiagram.DrinfeldKohnoLieAlgebra.existsUnique_lieHom_proved
#print axioms ChordDiagram.DrinfeldKohnoLieAlgebra.existsUnique_lieHom_proved
