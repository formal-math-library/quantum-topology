/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.ClassicalShadow.Statements
import Canon.Skein.ClassicalShadow.Proofs.PunctureInvariant

example : type_of% @Skein.existsUnique_isClassicalShadow_and_isPunctureInvariant := @Skein.existsUnique_isClassicalShadow_and_isPunctureInvariant_proved
#print axioms Skein.existsUnique_isClassicalShadow_and_isPunctureInvariant_proved
