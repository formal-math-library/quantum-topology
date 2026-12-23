/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Tilting.Category.Statements
import Canon.Tilting.Category.Proofs.Fusion

example : type_of% @Tilting.isFusion_quotient_negligible := @Tilting.isFusion_quotient_negligible_proved
#print axioms Tilting.isFusion_quotient_negligible_proved
