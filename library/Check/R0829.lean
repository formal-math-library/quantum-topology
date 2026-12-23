/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.MappingClassGroup.Statements
import Canon.Surface.MappingClassGroup.Proofs

example : type_of% @Surface.isFinitelyPresented_mod_genus_two := @Surface.isFinitelyPresented_mod_genus_two_proved
#print axioms Surface.isFinitelyPresented_mod_genus_two_proved
