/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.RankFiniteness.Fusion.Statements
import Canon.TensorCat.RankFiniteness.Fusion.Proofs

example : type_of% @TensorCat.rank_finiteness_pivotal_rank_three := @TensorCat.rank_finiteness_pivotal_rank_three_proved
#print axioms TensorCat.rank_finiteness_pivotal_rank_three_proved
