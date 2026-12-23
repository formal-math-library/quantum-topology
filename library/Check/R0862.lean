/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.KimRolfsenOrder.Statements
import Canon.Braid.KimRolfsenOrder.Proofs

example : type_of% @Braid.PureBraidGroup.combing_magnus_biOrdering := @Braid.PureBraidGroup.combing_magnus_biOrdering_proved
#print axioms Braid.PureBraidGroup.combing_magnus_biOrdering_proved
