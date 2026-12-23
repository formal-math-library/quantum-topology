/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.GradedExtension.Statements
import Canon.TensorCat.GradedExtension.Proofs

example : type_of% @TensorCat.exists_torsor_lift_brauerPicard := @TensorCat.exists_torsor_lift_brauerPicard_proved
#print axioms TensorCat.exists_torsor_lift_brauerPicard_proved
