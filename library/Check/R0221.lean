/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.RankFiniteness.IntegerFPdim.Statements
import Canon.TensorCat.RankFiniteness.IntegerFPdim.Proofs

example : type_of% @TensorCat.finite_fusion_of_rank_of_integer_FPdimCat := @TensorCat.finite_fusion_of_rank_of_integer_FPdimCat_proved
#print axioms TensorCat.finite_fusion_of_rank_of_integer_FPdimCat_proved
