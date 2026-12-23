/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.UniversalGrading.Statements
import Canon.TensorCat.UniversalGrading.Proofs.Existence

example : type_of% @TensorCat.trivialComponent_eq_adjointSubcategory_of_isUniversal := @TensorCat.trivialComponent_eq_adjointSubcategory_of_isUniversal_proved
#print axioms TensorCat.trivialComponent_eq_adjointSubcategory_of_isUniversal_proved
