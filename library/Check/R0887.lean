/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Artin.Statements
import Canon.Braid.Artin.Proofs

example : type_of% @Braid.artinRepresentation_faithful := @Braid.artinRepresentation_faithful_proved
#print axioms Braid.artinRepresentation_faithful_proved
