/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.AltlandZirnbauer.Crystalline.Statements
import Canon.AltlandZirnbauer.Crystalline.Proofs

example : type_of% @AltlandZirnbauer.band_insulator_classification := @AltlandZirnbauer.band_insulator_classification_proved
#print axioms AltlandZirnbauer.band_insulator_classification_proved
