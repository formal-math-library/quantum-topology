/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surgery.ZeroSurgery.Statements
import Canon.Surgery.ZeroSurgery.Proofs.Irreducible

example : type_of% @Knot.isIrreducible_of_isDehnSurgery := @Knot.isIrreducible_of_isDehnSurgery_proved
#print axioms Knot.isIrreducible_of_isDehnSurgery_proved
