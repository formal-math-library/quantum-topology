/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.KimRolfsenOrder.Statements
import Canon.Braid.KimRolfsenOrder.Proofs

example : type_of% @Braid.PureBraidGroup.pureBraidGroup_biOrderable := @Braid.PureBraidGroup.pureBraidGroup_biOrderable_proved
#print axioms Braid.PureBraidGroup.pureBraidGroup_biOrderable_proved
