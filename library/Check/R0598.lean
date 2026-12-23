/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.UniversalGrading.Statements
import Canon.TensorCat.UniversalGrading.Proofs.Centralizer

example : type_of% @TensorCat.centralizer_adjointSubcategory_eq_maximalPointedSubcategory := @TensorCat.centralizer_adjointSubcategory_eq_maximalPointedSubcategory_proved
#print axioms TensorCat.centralizer_adjointSubcategory_eq_maximalPointedSubcategory_proved
