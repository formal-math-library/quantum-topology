/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.GenusAdditivity.Statements
import Canon.Knot.GenusAdditivity.Proofs

example : type_of% @Knot.genus_eq_add_of_isSphereConnectedSum := @Knot.genus_eq_add_of_isSphereConnectedSum_proved
#print axioms Knot.genus_eq_add_of_isSphereConnectedSum_proved
