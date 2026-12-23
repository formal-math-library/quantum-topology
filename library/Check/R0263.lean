/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Tilting.Modular.Statements
import Canon.Tilting.Modular.Proofs

example : type_of% @Tilting.isModular_quotient_negligible := @Tilting.isModular_quotient_negligible_proved
#print axioms Tilting.isModular_quotient_negligible_proved
