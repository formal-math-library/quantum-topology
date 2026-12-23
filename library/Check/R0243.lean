/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Magnus.Statements
import Canon.Braid.Magnus.Proofs

example : type_of% @Braid.magnus_universal_vassiliev := @Braid.magnus_universal_vassiliev_proved
#print axioms Braid.magnus_universal_vassiliev_proved
