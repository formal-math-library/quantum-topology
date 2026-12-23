/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DehnSurgery.Cosmetic.Statements
import Canon.DehnSurgery.Cosmetic.Proofs.SlopeEqNeg

example : type_of% @DehnSurgery.slope_eq_neg_of_purelyCosmetic := @DehnSurgery.slope_eq_neg_of_purelyCosmetic_proved
#print axioms DehnSurgery.slope_eq_neg_of_purelyCosmetic_proved
