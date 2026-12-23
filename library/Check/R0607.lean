/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.PointedBraided.Statements
import Canon.TensorCat.PointedBraided.Proofs.PreMetricGroup

example : type_of% @TensorCat.pointedBraidedFusion_classified_by_preMetricGroup := @TensorCat.pointedBraidedFusion_classified_by_preMetricGroup_proved
#print axioms TensorCat.pointedBraidedFusion_classified_by_preMetricGroup_proved
