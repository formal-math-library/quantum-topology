/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surgery.ZeroSurgery.Statements
import Canon.Surgery.ZeroSurgery.Proofs.GenusBound

example : type_of% @Knot.genus_le_of_isDehnSurgery_of_isConnected_compl := @Knot.genus_le_of_isDehnSurgery_of_isConnected_compl_proved
#print axioms Knot.genus_le_of_isDehnSurgery_of_isConnected_compl_proved
