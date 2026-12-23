/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.TransverseCLink.Statements
import Canon.Knot.TransverseCLink.Proofs

example : type_of% @Knot.equivalent_isTransverseCLink_iff_equivalent_closure := @Knot.equivalent_isTransverseCLink_iff_equivalent_closure_proved
#print axioms Knot.equivalent_isTransverseCLink_iff_equivalent_closure_proved
