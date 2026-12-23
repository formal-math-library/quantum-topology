/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.CassonGordon.Statements
import Canon.Manifold3.CassonGordon.Proofs

example : type_of% @Manifold3.stronglyIrreducible_of_nonHaken := @Manifold3.stronglyIrreducible_of_nonHaken_proved
#print axioms Manifold3.stronglyIrreducible_of_nonHaken_proved
