/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.HeegaardFloer.Involutive.Statements
import Canon.HeegaardFloer.Involutive.Proofs.Invariance

example : type_of% @HeegaardFloer.involutiveHomology_invariant := @HeegaardFloer.involutiveHomology_invariant_proved
#print axioms HeegaardFloer.involutiveHomology_invariant_proved
