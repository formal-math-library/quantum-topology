/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Tilting.Category.Statements
import Canon.Tilting.Category.Proofs.Alcove

example : type_of% @Tilting.dim_ne_zero_iff_mem_alcove := @Tilting.dim_ne_zero_iff_mem_alcove_proved
#print axioms Tilting.dim_ne_zero_iff_mem_alcove_proved
