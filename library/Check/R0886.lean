/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Artin.Statements
import Canon.Braid.Artin.Proofs

example : type_of% @Braid.configPureBraidGroup_combing := @Braid.configPureBraidGroup_combing_proved
#print axioms Braid.configPureBraidGroup_combing_proved
