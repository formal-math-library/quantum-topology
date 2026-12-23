/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.TwistGaussSum.Statements
import Canon.TensorCat.TwistGaussSum.Proofs

example : type_of% @TensorCat.twist_gaussSum_properties := @TensorCat.twist_gaussSum_properties_proved
#print axioms TensorCat.twist_gaussSum_properties_proved
