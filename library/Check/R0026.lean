/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Homological.Representation.Statements
import Canon.Braid.Homological.Representation.Proofs

example : type_of% @Braid.coverHomologyRep_injective := @Braid.coverHomologyRep_injective_proved
#print axioms Braid.coverHomologyRep_injective_proved
