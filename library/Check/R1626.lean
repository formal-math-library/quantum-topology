/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.HeegaardFloer.LSpaceConjecture.Statements
import Canon.HeegaardFloer.LSpaceConjecture.Proofs.GraphManifold

example : type_of% @HeegaardFloer.not_isLSpace_iff_leftOrderable_of_isGraphManifold := @HeegaardFloer.not_isLSpace_iff_leftOrderable_of_isGraphManifold_proved
#print axioms HeegaardFloer.not_isLSpace_iff_leftOrderable_of_isGraphManifold_proved
