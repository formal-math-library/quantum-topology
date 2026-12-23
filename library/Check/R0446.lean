/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Homfly.Invariant.Statements
import Canon.Homfly.Invariant.Proofs

example : type_of% @Homfly.existsUnique_isHomflyPolynomial := @Homfly.existsUnique_isHomflyPolynomial_proved
#print axioms Homfly.existsUnique_isHomflyPolynomial_proved
