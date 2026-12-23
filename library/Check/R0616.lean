/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Burau.Faithfulness.Statements
import Canon.Burau.Faithfulness.Proofs

example : type_of% @Burau.exists_ne_one_rowReducedBurau_five_eq_one := @Burau.exists_ne_one_rowReducedBurau_five_eq_one_proved
#print axioms Burau.exists_ne_one_rowReducedBurau_five_eq_one_proved
