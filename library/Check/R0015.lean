/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.GordonLuecke.Complement.Statements
import Canon.Knot.GordonLuecke.Complement.Proofs

example : type_of% @Knot.coarseEquivalent_of_homeomorph_compl := @Knot.coarseEquivalent_of_homeomorph_compl_proved
#print axioms Knot.coarseEquivalent_of_homeomorph_compl_proved
