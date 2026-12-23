/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.PivotalCover.Statements
import Canon.TensorCat.PivotalCover.Proofs

example : type_of% @TensorCat.PivotalCover.dim_dual := @TensorCat.PivotalCover.dim_dual_proved
#print axioms TensorCat.PivotalCover.dim_dual_proved
