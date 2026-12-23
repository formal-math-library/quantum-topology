/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.Mutation.Statements
import Canon.Khovanov.Mutation.Proofs

example : type_of% @KhovanovB.nonempty_homology_linearEquiv_of_isMutant := @KhovanovB.nonempty_homology_linearEquiv_of_isMutant_proved
#print axioms KhovanovB.nonempty_homology_linearEquiv_of_isMutant_proved
