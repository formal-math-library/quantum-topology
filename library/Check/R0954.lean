/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LinkPoly.Mutation.Statements
import Canon.LinkPoly.Mutation.Proofs.HomflyKauffman

example : type_of% @LinkPoly.homfly_kauffman_eq_of_isMutant := @LinkPoly.homfly_kauffman_eq_of_isMutant_proved
#print axioms LinkPoly.homfly_kauffman_eq_of_isMutant_proved
