/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.ReidemeisterIII.Statements
import Canon.Khovanov.ReidemeisterIII.Proofs

example : type_of% @KhovanovB.homology_reidemeisterIII := @KhovanovB.homology_reidemeisterIII_proved
#print axioms KhovanovB.homology_reidemeisterIII_proved
