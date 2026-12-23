/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Trichotomy.Statements
import Canon.Knot.Trichotomy.Proofs.Exclusions

example : type_of% @Knot.exists_completeStructure_compl_of_not_isTorusKnot_or_isSatellite := @Knot.exists_completeStructure_compl_of_not_isTorusKnot_or_isSatellite_proved
#print axioms Knot.exists_completeStructure_compl_of_not_isTorusKnot_or_isSatellite_proved
