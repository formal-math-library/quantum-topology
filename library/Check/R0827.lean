/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.SymmetricMappingClass.Statements
import Canon.Surface.SymmetricMappingClass.Proofs

example : type_of% @Surface.exists_symmetricMod_hom_sphere := @Surface.exists_symmetricMod_hom_sphere_proved
#print axioms Surface.exists_symmetricMod_hom_sphere_proved
