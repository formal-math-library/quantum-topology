/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.HeegaardSplitting.Statements
import Canon.Manifold3.HeegaardSplitting.Proofs

example : type_of% @Manifold3.exists_isHeegaardSplitting := @Manifold3.exists_isHeegaardSplitting_proved
#print axioms Manifold3.exists_isHeegaardSplitting_proved
