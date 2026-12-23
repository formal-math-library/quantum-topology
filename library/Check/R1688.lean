/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.HeegaardFloer.Involutive.Statements
import Canon.HeegaardFloer.Involutive.Proofs.Sandwich

example : type_of% @HeegaardFloer.lower_le_correctionTerm_le_upper := @HeegaardFloer.lower_le_correctionTerm_le_upper_proved
#print axioms HeegaardFloer.lower_le_correctionTerm_le_upper_proved
