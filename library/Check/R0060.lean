/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Alexander.Statements
import Canon.Braid.Alexander.Proofs

example : type_of% @Braid.exists_isClosure := @Braid.exists_isClosure_proved
#print axioms Braid.exists_isClosure_proved
