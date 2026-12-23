/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Alexander.ConwaySkein.Statements
import Canon.Alexander.ConwaySkein.Proofs

example : type_of% @Alexander.existsUnique_conwayPolynomial := @Alexander.existsUnique_conwayPolynomial_proved
#print axioms Alexander.existsUnique_conwayPolynomial_proved
