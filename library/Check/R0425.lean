/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.TwistedCharacter.Statements
import Canon.Skein.TwistedCharacter.Proofs

example : type_of% @Skein.existsUnique_twistedCharacter_isClassicalShadow := @Skein.existsUnique_twistedCharacter_isClassicalShadow_proved
#print axioms Skein.existsUnique_twistedCharacter_isClassicalShadow_proved
