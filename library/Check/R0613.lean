/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Burau.Faithfulness.Statements
import Canon.Burau.Faithfulness.Proofs

example : type_of% @Burau.reducedBurau_injective_of_le_three := @Burau.reducedBurau_injective_of_le_three_proved
#print axioms Burau.reducedBurau_injective_of_le_three_proved
