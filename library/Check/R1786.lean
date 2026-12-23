/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.InfinityCat.PrR.Statements
import Canon.InfinityCat.PrR.Proofs.LimitsAndColimits

example : type_of% @InfinityCat.exists_prL_op_equivalence_prR := @InfinityCat.exists_prL_op_equivalence_prR_proved
#print axioms InfinityCat.exists_prL_op_equivalence_prR_proved
