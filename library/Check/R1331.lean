/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.EllipticHall.HilbertInvariant.Statements
import Canon.EllipticHall.HilbertInvariant.Proofs

example : type_of% @EllipticHall.HallAlgebra.superpolynomial_eq_hilbertSchemeInvariant := @EllipticHall.HallAlgebra.superpolynomial_eq_hilbertSchemeInvariant_proved
#print axioms EllipticHall.HallAlgebra.superpolynomial_eq_hilbertSchemeInvariant_proved
