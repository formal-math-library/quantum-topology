/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KnotContact.Statements
import Canon.KnotContact.Proofs.AugmentationTrefoil

example : type_of% @KnotContact.aenv_rightTrefoil := @KnotContact.aenv_rightTrefoil_proved
#print axioms KnotContact.aenv_rightTrefoil_proved
