/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.MappingClassHomology.Statements
import Canon.Surface.MappingClassHomology.Proofs.Harer

example : type_of% @Surface.groupHomology_two_equiv_int := @Surface.groupHomology_two_equiv_int_proved
#print axioms Surface.groupHomology_two_equiv_int_proved
