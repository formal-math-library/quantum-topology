/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ModularExtension.Product.Statements
import Canon.ModularExtension.Product.Proofs

example : type_of% @TensorCat.mext_sVec_group_and_torsor := @TensorCat.mext_sVec_group_and_torsor_proved
#print axioms TensorCat.mext_sVec_group_and_torsor_proved
