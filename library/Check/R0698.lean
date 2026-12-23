/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.BatsonSeed.Statements
import Canon.Khovanov.BatsonSeed.Proofs

example : type_of% @KhovanovB.batsonSeed_homology_iso_splitUnion := @KhovanovB.batsonSeed_homology_iso_splitUnion_proved
#print axioms KhovanovB.batsonSeed_homology_iso_splitUnion_proved
