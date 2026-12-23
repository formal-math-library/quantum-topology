/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Tilting.Category.Statements
import Canon.Tilting.Category.Proofs.BarrettWestbury

example : type_of% @Tilting.isSpherical_and_quotient_categoryDim_ne_zero := @Tilting.isSpherical_and_quotient_categoryDim_ne_zero_proved
#print axioms Tilting.isSpherical_and_quotient_categoryDim_ne_zero_proved
