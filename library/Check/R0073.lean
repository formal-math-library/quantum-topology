/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.APolynomial.BoundarySlopes.Statements
import Canon.APolynomial.BoundarySlopes.Proofs

example : type_of% @APolynomial.exists_isIdealPoint_hasBoundarySlope_of_isNewtonSide := @APolynomial.exists_isIdealPoint_hasBoundarySlope_of_isNewtonSide_proved
#print axioms APolynomial.exists_isIdealPoint_hasBoundarySlope_of_isNewtonSide_proved
