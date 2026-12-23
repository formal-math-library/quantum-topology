/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.SeifertInvariants.Statements
import Canon.Manifold3.SeifertInvariants.Proofs

example : type_of% @Manifold3.existsUnique_normalised_invariants := @Manifold3.existsUnique_normalised_invariants_proved
#print axioms Manifold3.existsUnique_normalised_invariants_proved
