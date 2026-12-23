/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.GCrossed.Statements
import Canon.TensorCat.GCrossed.Proofs

example : type_of% @TensorCat.rank_finiteness_gCrossed := @TensorCat.rank_finiteness_gCrossed_proved
#print axioms TensorCat.rank_finiteness_gCrossed_proved
