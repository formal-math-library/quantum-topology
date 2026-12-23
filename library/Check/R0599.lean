/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.UniversalGrading.Statements
import Canon.TensorCat.UniversalGrading.Proofs.PrimePower

example : type_of% @TensorCat.isUpperCentralNilpotent_of_FPdimCat_eq_primePow := @TensorCat.isUpperCentralNilpotent_of_FPdimCat_eq_primePow_proved
#print axioms TensorCat.isUpperCentralNilpotent_of_FPdimCat_eq_primePow_proved
