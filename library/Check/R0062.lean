/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.FramedAlexander.Statements
import Canon.Braid.FramedAlexander.Proofs

example : type_of% @Braid.exists_isBlackboardClosure := @Braid.exists_isBlackboardClosure_proved
#print axioms Braid.exists_isBlackboardClosure_proved
