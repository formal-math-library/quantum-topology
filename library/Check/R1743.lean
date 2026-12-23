/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DerivedGeometry.SchemeStack.Statements
import Canon.DerivedGeometry.SchemeStack.Proofs

example : type_of% @DerivedGeometry.classical_schemes_embed := @DerivedGeometry.classical_schemes_embed_proved
#print axioms DerivedGeometry.classical_schemes_embed_proved
