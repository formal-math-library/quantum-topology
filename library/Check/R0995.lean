/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.Mutation.Statements
import Canon.Khovanov.Mutation.Proofs

example : type_of% @OddKhovanov.nonempty_homology_addEquiv_of_isMutant := @OddKhovanov.nonempty_homology_addEquiv_of_isMutant_proved
#print axioms OddKhovanov.nonempty_homology_addEquiv_of_isMutant_proved
