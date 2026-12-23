/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.SymmetricMappingClass.Statements
import Canon.Surface.SymmetricMappingClass.Proofs.GenusTwo

example : type_of% @Surface.symmetricMod_eq_top_of_genus_two := @Surface.symmetricMod_eq_top_of_genus_two_proved
#print axioms Surface.symmetricMod_eq_top_of_genus_two_proved
