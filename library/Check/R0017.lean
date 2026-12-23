/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.GordonLuecke.Surgery.Statements
import Canon.Knot.GordonLuecke.Surgery.Proofs

example : type_of% @Knot.coarseEquivalent_unknot_of_isDehnSurgeryAlong_homeomorph_sphere := @Knot.coarseEquivalent_unknot_of_isDehnSurgeryAlong_homeomorph_sphere_proved
#print axioms Knot.coarseEquivalent_unknot_of_isDehnSurgeryAlong_homeomorph_sphere_proved
