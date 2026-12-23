/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.JohnsonHomomorphism.Statements
import Canon.Surface.JohnsonHomomorphism.Proofs

example : type_of% @Surface.existsUnique_isJohnsonHomomorphism_and_surjective := @Surface.existsUnique_isJohnsonHomomorphism_and_surjective_proved
#print axioms Surface.existsUnique_isJohnsonHomomorphism_and_surjective_proved
