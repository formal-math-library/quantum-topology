/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Alexander.Torres.Statements
import Canon.Alexander.Torres.Proofs.Reduction

example : type_of% @Knot.Link.torres_reduction := @Knot.Link.torres_reduction_proved
#print axioms Knot.Link.torres_reduction_proved
