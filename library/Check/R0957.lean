/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LinkPoly.Mutation.Statements
import Canon.LinkPoly.Mutation.Proofs.ColouredJones

example : type_of% @LinkPoly.coloredJones_eq_of_isMutant := @LinkPoly.coloredJones_eq_of_isMutant_proved
#print axioms LinkPoly.coloredJones_eq_of_isMutant_proved
