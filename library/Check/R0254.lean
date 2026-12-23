/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WKnot.FiniteType.Statements
import Canon.WKnot.FiniteType.Proofs

example : type_of% @WKnot.exists_expansion_longWKnot := @WKnot.exists_expansion_longWKnot_proved
#print axioms WKnot.exists_expansion_longWKnot_proved
