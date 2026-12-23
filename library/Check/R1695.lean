/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Sutured.Floer.Statements
import Canon.Sutured.Floer.Proofs.ProductDetection

example : type_of% @Sutured.isProduct_iff_of_isSFH := @Sutured.isProduct_iff_of_isSFH_proved
#print axioms Sutured.isProduct_iff_of_isSFH_proved
