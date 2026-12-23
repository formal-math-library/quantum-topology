/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Tilting.Ribbon.Statements
import Canon.Tilting.Ribbon.Proofs

example : type_of% @Tilting.exists_braidedCategory_isRibbon := @Tilting.exists_braidedCategory_isRibbon_proved
#print axioms Tilting.exists_braidedCategory_isRibbon_proved
