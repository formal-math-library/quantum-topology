/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LinkPoly.JonesComplexity.Statements
import Canon.LinkPoly.JonesComplexity.Proofs

example : type_of% @LinkPoly.jones_evaluation_dichotomy := @LinkPoly.jones_evaluation_dichotomy_proved
#print axioms LinkPoly.jones_evaluation_dichotomy_proved
