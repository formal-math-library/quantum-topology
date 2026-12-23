/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.HeegaardSplitting.Statements
import Canon.Manifold3.HeegaardSplitting.Proofs

example : type_of% @Manifold3.exists_stabilisations_ambientIsotopic := @Manifold3.exists_stabilisations_ambientIsotopic_proved
#print axioms Manifold3.exists_stabilisations_ambientIsotopic_proved
