/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DehnSurgery.Cosmetic.Statements
import Canon.DehnSurgery.Cosmetic.Proofs.TauEqZero

example : type_of% @DehnSurgery.isTau_iff_eq_zero_of_purelyCosmetic := @DehnSurgery.isTau_iff_eq_zero_of_purelyCosmetic_proved
#print axioms DehnSurgery.isTau_iff_eq_zero_of_purelyCosmetic_proved
