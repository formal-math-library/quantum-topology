/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.QuasiAlternating.Statements
import Canon.Khovanov.QuasiAlternating.Proofs

example : type_of% @KhovanovB.lee_nonSplit_alternating := @KhovanovB.lee_nonSplit_alternating_proved
#print axioms KhovanovB.lee_nonSplit_alternating_proved
