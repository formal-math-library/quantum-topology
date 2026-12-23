/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.Mutation.Statements
import Canon.Khovanov.Mutation.Proofs

example : type_of% @KhovanovB.finrank_homology_eq_of_isMutant := @KhovanovB.finrank_homology_eq_of_isMutant_proved
#print axioms KhovanovB.finrank_homology_eq_of_isMutant_proved
