/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Alexander.Torres.Statements
import Canon.Alexander.Torres.Proofs.ReductionTwo

example : type_of% @Knot.Link.torres_reduction_two := @Knot.Link.torres_reduction_two_proved
#print axioms Knot.Link.torres_reduction_two_proved
