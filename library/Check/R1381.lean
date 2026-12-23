/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Transverse.Statements
import Canon.Knot.Transverse.Proofs

example : type_of% @Knot.Link.isTransverseSelfLinkingNumber_exponentSum_sub := @Knot.Link.isTransverseSelfLinkingNumber_exponentSum_sub_proved
#print axioms Knot.Link.isTransverseSelfLinkingNumber_exponentSum_sub_proved
