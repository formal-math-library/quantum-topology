/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surgery.ZeroSurgery.Statements
import Canon.Surgery.ZeroSurgery.Proofs.PropertyR

example : type_of% @Knot.isotopic_unknot_of_isDehnSurgery := @Knot.isotopic_unknot_of_isDehnSurgery_proved
#print axioms Knot.isotopic_unknot_of_isDehnSurgery_proved
