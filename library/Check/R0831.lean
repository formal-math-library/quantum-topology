/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.RankFiniteness.Fusion.Statements
import Canon.TensorCat.RankFiniteness.Fusion.Proofs

example : type_of% @TensorCat.rank_finiteness_fusion_of_rank_le_two := @TensorCat.rank_finiteness_fusion_of_rank_le_two_proved
#print axioms TensorCat.rank_finiteness_fusion_of_rank_le_two_proved
