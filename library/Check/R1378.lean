/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.JohnsonHomomorphism.Statements
import Canon.Surface.JohnsonHomomorphism.Proofs.AbelianisationTheorem

example : type_of% @Surface.abelianization_torelliGroup := @Surface.abelianization_torelliGroup_proved
#print axioms Surface.abelianization_torelliGroup_proved
