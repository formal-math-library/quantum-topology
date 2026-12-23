/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.ReidemeisterOne.Statements
import Canon.Khovanov.ReidemeisterOne.Proofs

example : type_of% @KhovanovB.exists_reidemeisterOne_decomposition := @KhovanovB.exists_reidemeisterOne_decomposition_proved
#print axioms KhovanovB.exists_reidemeisterOne_decomposition_proved
