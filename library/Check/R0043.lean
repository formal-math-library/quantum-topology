/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.Lee.Statements
import Canon.Khovanov.Lee.Proofs

example : type_of% @KhovanovB.finrank_leeHomology := @KhovanovB.finrank_leeHomology_proved
#print axioms KhovanovB.finrank_leeHomology_proved
