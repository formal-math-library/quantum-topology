/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Bordism.Higher.ClosedOneMorphism.Statements
import Canon.Bordism.Higher.ClosedOneMorphism.Proofs

example : type_of% @HigherBord.hasInvertibleTorusValues_of_factorsThroughPicard := @HigherBord.hasInvertibleTorusValues_of_factorsThroughPicard_proved
#print axioms HigherBord.hasInvertibleTorusValues_of_factorsThroughPicard_proved
