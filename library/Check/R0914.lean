/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Periodic.Statements
import Canon.Knot.Periodic.Proofs

example : type_of% @Knot.Link.jonesPolynomial_sub_invert_mem := @Knot.Link.jonesPolynomial_sub_invert_mem_proved
#print axioms Knot.Link.jonesPolynomial_sub_invert_mem_proved
