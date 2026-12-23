/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.AltlandZirnbauer.Crystalline.Statements
import Canon.AltlandZirnbauer.Crystalline.Proofs

example : type_of% @AltlandZirnbauer.crystalline_phases := @AltlandZirnbauer.crystalline_phases_proved
#print axioms AltlandZirnbauer.crystalline_phases_proved
