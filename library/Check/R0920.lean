/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.KohnoLie.Statements
import Canon.Braid.KohnoLie.Proofs

example : type_of% @Braid.PureBraidGroup.exists_lieEquiv_lowerCentralGraded := @Braid.PureBraidGroup.exists_lieEquiv_lowerCentralGraded_proved
#print axioms Braid.PureBraidGroup.exists_lieEquiv_lowerCentralGraded_proved
