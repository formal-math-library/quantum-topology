/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LinkPoly.Mutation.Statements
import Canon.LinkPoly.Mutation.Proofs.TwoParallel

example : type_of% @LinkPoly.homfly_twoParallel_eq_of_isMutant := @LinkPoly.homfly_twoParallel_eq_of_isMutant_proved
#print axioms LinkPoly.homfly_twoParallel_eq_of_isMutant_proved
