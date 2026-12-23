/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Artin.Statements
import Canon.Braid.Artin.Proofs

example : type_of% @Braid.braidGroup_equiv_configBraidGroup := @Braid.braidGroup_equiv_configBraidGroup_proved
#print axioms Braid.braidGroup_equiv_configBraidGroup_proved
