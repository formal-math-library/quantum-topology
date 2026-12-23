/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Dehornoy.Statements
import Canon.Braid.Dehornoy.Proofs.BiOrderable

example : type_of% @Braid.BraidGroup.biOrderable_two_and_not_biOrderable_of_three_le := @Braid.BraidGroup.biOrderable_two_and_not_biOrderable_of_three_le_proved
#print axioms Braid.BraidGroup.biOrderable_two_and_not_biOrderable_of_three_le_proved
