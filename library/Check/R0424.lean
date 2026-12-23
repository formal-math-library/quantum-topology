/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.ClassicalShadow.Statements
import Canon.Skein.ClassicalShadow.Proofs

example : type_of% @Skein.existsUnique_isClassicalShadow := @Skein.existsUnique_isClassicalShadow_proved
#print axioms Skein.existsUnique_isClassicalShadow_proved
