/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Homological.HalfTwist.Statements
import Canon.Braid.Homological.HalfTwist.Proofs

example : type_of% @Braid.coverHomologyRep_halfTwist := @Braid.coverHomologyRep_halfTwist_proved
#print axioms Braid.coverHomologyRep_halfTwist_proved
