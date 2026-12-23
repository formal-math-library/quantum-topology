/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.RogerYang.Statements
import Canon.Skein.RogerYang.Proofs

example : type_of% @Skein.RogerYang.existsUnique_stacking_product := @Skein.RogerYang.existsUnique_stacking_product_proved
#print axioms Skein.RogerYang.existsUnique_stacking_product_proved
