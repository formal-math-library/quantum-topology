/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.MappingClassHomology.Statements
import Canon.Surface.MappingClassHomology.Proofs

example : type_of% @Surface.mod_isPerfect := @Surface.mod_isPerfect_proved
#print axioms Surface.mod_isPerfect_proved
