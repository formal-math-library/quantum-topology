/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LinkPoly.UnnormalizedJones.Statements
import Canon.LinkPoly.UnnormalizedJones.Proofs

example : type_of% @LinkPoly.eval₂_jones_mul_eq_unnormalizedJones := @LinkPoly.eval₂_jones_mul_eq_unnormalizedJones_proved
#print axioms LinkPoly.eval₂_jones_mul_eq_unnormalizedJones_proved
