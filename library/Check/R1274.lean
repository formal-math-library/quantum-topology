/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.KnightMove.Statements
import Canon.Khovanov.KnightMove.Proofs

example : type_of% @KhovanovB.exists_knot_leePageDifferential_two_ne_zero := @KhovanovB.exists_knot_leePageDifferential_two_ne_zero_proved
#print axioms KhovanovB.exists_knot_leePageDifferential_two_ne_zero_proved
