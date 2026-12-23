/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.HeegaardFloer.LSpaceConjecture.Statements
import Canon.HeegaardFloer.LSpaceConjecture.Proofs.Obstruction

example : type_of% @HeegaardFloer.not_isLSpace_of_isTaut := @HeegaardFloer.not_isLSpace_of_isTaut_proved
#print axioms HeegaardFloer.not_isLSpace_of_isTaut_proved
