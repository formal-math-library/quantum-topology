/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KnotContact.Statements
import Canon.KnotContact.Proofs.AugmentationUnknot

example : type_of% @KnotContact.aenv_unknot := @KnotContact.aenv_unknot_proved
#print axioms KnotContact.aenv_unknot_proved
