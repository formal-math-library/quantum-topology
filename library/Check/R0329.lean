/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.ReidemeisterII.Statements
import Canon.Khovanov.ReidemeisterII.Proofs

example : type_of% @KhovanovB.homology_reidemeisterII := @KhovanovB.homology_reidemeisterII_proved
#print axioms KhovanovB.homology_reidemeisterII_proved
