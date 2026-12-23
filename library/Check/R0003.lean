/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Dehornoy.Statements
import Canon.Braid.Dehornoy.Proofs.LeftOrderable

example : type_of% @Braid.BraidGroup.dehornoyLT_isStrictTotalOrder := @Braid.BraidGroup.dehornoyLT_isStrictTotalOrder_proved
#print axioms Braid.BraidGroup.dehornoyLT_isStrictTotalOrder_proved
