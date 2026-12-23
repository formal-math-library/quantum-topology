/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KnotContact.Statements
import Canon.KnotContact.Proofs

example : type_of% @KnotContact.aenv_figureEight := @KnotContact.aenv_figureEight_proved
#print axioms KnotContact.aenv_figureEight_proved
