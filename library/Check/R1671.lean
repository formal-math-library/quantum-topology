/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surgery.UnknotCharacterisation.Statements
import Canon.Surgery.UnknotCharacterisation.Proofs

example : type_of% @Knot.isotopicB_unknot_of_nonIntegralSurgery := @Knot.isotopicB_unknot_of_nonIntegralSurgery_proved
#print axioms Knot.isotopicB_unknot_of_nonIntegralSurgery_proved
