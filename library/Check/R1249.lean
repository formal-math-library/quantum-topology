/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.GradedExtension.Statements
import Canon.TensorCat.GradedExtension.Proofs

example : type_of% @TensorCat.nonempty_lift_brauerPicard_iff := @TensorCat.nonempty_lift_brauerPicard_iff_proved
#print axioms TensorCat.nonempty_lift_brauerPicard_iff_proved
