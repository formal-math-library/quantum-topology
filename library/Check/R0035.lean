/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.SufficientlyLarge.Statements
import Canon.Manifold3.SufficientlyLarge.Proofs

example : type_of% @Manifold3.isSufficientlyLarge_of_boundary_nonempty_or_cohomology_ne_zero := @Manifold3.isSufficientlyLarge_of_boundary_nonempty_or_cohomology_ne_zero_proved
#print axioms Manifold3.isSufficientlyLarge_of_boundary_nonempty_or_cohomology_ne_zero_proved
