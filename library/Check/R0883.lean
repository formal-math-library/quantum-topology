/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Artin.Statements
import Canon.Braid.Artin.Proofs.GeometricBraids

example : type_of% @Braid.configBraidGroup_equiv_planeBraidGroup := @Braid.configBraidGroup_equiv_planeBraidGroup_proved
#print axioms Braid.configBraidGroup_equiv_planeBraidGroup_proved
