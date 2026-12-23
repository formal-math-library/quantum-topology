/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Sutured.Floer.Statements
import Canon.Sutured.Floer.Proofs.Invariance

example : type_of% @Sutured.isSFH_invariance := @Sutured.isSFH_invariance_proved
#print axioms Sutured.isSFH_invariance_proved
