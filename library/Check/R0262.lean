/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Tilting.FusionRules.Statements
import Canon.Tilting.FusionRules.Proofs

example : type_of% @Tilting.fusionCoeff_quotient_negligible_eq_finsum := @Tilting.fusionCoeff_quotient_negligible_eq_finsum_proved
#print axioms Tilting.fusionCoeff_quotient_negligible_eq_finsum_proved
