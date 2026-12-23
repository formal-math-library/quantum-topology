/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surgery.ZeroSurgery.Statements
import Canon.Surgery.ZeroSurgery.Proofs.Norm

example : type_of% @Knot.thurstonNorm_eq_of_isDehnSurgery := @Knot.thurstonNorm_eq_of_isDehnSurgery_proved
#print axioms Knot.thurstonNorm_eq_of_isDehnSurgery_proved
