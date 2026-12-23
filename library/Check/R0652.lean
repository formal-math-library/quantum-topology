/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector.Statements
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector.Proofs

example : type_of% @BarNatan.universalProjector_unique := @BarNatan.universalProjector_unique_proved
#print axioms BarNatan.universalProjector_unique_proved
