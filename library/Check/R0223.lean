/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.LowRankClassification.Statements
import Canon.TensorCat.LowRankClassification.Proofs

example : type_of% @TensorCat.primeModular_rank_le_five_classification := @TensorCat.primeModular_rank_le_five_classification_proved
#print axioms TensorCat.primeModular_rank_le_five_classification_proved
