/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LinkPoly.HomflyComplexity.Statements
import Canon.LinkPoly.HomflyComplexity.Proofs

example : type_of% @LinkPoly.homflyPT_complexity := @LinkPoly.homflyPT_complexity_proved
#print axioms LinkPoly.homflyPT_complexity_proved
