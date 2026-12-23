/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Sutured.Floer.Statements
import Canon.Sutured.Floer.Proofs.TautDetection

example : type_of% @Sutured.isTaut_iff_nontrivial_of_isSFH := @Sutured.isTaut_iff_nontrivial_of_isSFH_proved
#print axioms Sutured.isTaut_iff_nontrivial_of_isSFH_proved
