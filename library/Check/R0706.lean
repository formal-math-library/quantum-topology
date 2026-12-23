/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.GroupTheoretical.Statements
import Canon.TensorCat.GroupTheoretical.Proofs.Centre

example : type_of% @TensorCat.exists_isLagrangianSubcategory_drinfeldCenter := @TensorCat.exists_isLagrangianSubcategory_drinfeldCenter_proved
#print axioms TensorCat.exists_isLagrangianSubcategory_drinfeldCenter_proved
