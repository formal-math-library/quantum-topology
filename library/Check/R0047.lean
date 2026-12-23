/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.MilnorConjecture.Statements
import Canon.Knot.MilnorConjecture.Proofs

example : type_of% @Knot.sliceGenus_torusKnot := @Knot.sliceGenus_torusKnot_proved
#print axioms Knot.sliceGenus_torusKnot_proved
