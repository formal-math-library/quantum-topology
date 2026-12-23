/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DehnSurgery.Cosmetic.Statements
import Canon.DehnSurgery.Cosmetic.Proofs.NotPurelyCosmetic

example : type_of% @DehnSurgery.not_purelyCosmetic_of_seifertGenus_eq_one := @DehnSurgery.not_purelyCosmetic_of_seifertGenus_eq_one_proved
#print axioms DehnSurgery.not_purelyCosmetic_of_seifertGenus_eq_one_proved
