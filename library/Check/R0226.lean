/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.RankFiniteness.Statements
import Canon.TensorCat.RankFiniteness.Proofs

example : type_of% @TensorCat.rank_finiteness_braided := @TensorCat.rank_finiteness_braided_proved
#print axioms TensorCat.rank_finiteness_braided_proved
