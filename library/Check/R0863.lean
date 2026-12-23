/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.KimRolfsenOrder.Statements
import Canon.Braid.KimRolfsenOrder.Proofs

example : type_of% @Braid.PureBraidGroup.positive_pure_wellOrdered := @Braid.PureBraidGroup.positive_pure_wellOrdered_proved
#print axioms Braid.PureBraidGroup.positive_pure_wellOrdered_proved
