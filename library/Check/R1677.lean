/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.SmithConjecture.Statements
import Canon.Knot.SmithConjecture.Proofs

example : type_of% @SmithConjecture.fixedPoints_isKnot := @SmithConjecture.fixedPoints_isKnot_proved
#print axioms SmithConjecture.fixedPoints_isKnot_proved
