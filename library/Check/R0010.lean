/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Garside.SuperSummit.Statements
import Canon.Garside.SuperSummit.Proofs

example : type_of% @Braid.superSummitSet_finite := @Braid.superSummitSet_finite_proved
#print axioms Braid.superSummitSet_finite_proved
