/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.RibbonConcordance.Statements
import Canon.Khovanov.RibbonConcordance.Proofs

example : type_of% @KhovanovB.reverse_leftInverse_of_isRibbonConcordance := @KhovanovB.reverse_leftInverse_of_isRibbonConcordance_proved
#print axioms KhovanovB.reverse_leftInverse_of_isRibbonConcordance_proved
