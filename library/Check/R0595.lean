/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.UniversalGrading.Statements
import Canon.TensorCat.UniversalGrading.Proofs.Existence

example : type_of% @TensorCat.exists_isUniversal_grading := @TensorCat.exists_isUniversal_grading_proved
#print axioms TensorCat.exists_isUniversal_grading_proved
