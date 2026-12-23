/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.SmithConjecture.Statements
import Canon.Knot.SmithConjecture.Proofs.Unknotted

example : type_of% @SmithConjecture.fixedPoints_isUnknotted := @SmithConjecture.fixedPoints_isUnknotted_proved
#print axioms SmithConjecture.fixedPoints_isUnknotted_proved
