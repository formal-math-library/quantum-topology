/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Homfly.OcneanuTrace.Statements
import Canon.Homfly.OcneanuTrace.Proofs

example : type_of% @Homfly.exists_isHomflyPolynomial_eq_ocneanuTrace := @Homfly.exists_isHomflyPolynomial_eq_ocneanuTrace_proved
#print axioms Homfly.exists_isHomflyPolynomial_eq_ocneanuTrace_proved
