/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surgery.UnknotCharacterisation.Statements
import Canon.Surgery.UnknotCharacterisation.Proofs.PropertyR

example : type_of% @Knot.isotopicB_unknot_of_zeroSurgery_homeomorphPreserves := @Knot.isotopicB_unknot_of_zeroSurgery_homeomorphPreserves_proved
#print axioms Knot.isotopicB_unknot_of_zeroSurgery_homeomorphPreserves_proved
