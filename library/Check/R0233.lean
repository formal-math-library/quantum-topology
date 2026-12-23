/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.TC.Subcategory.Statements
import Canon.TensorCat.TC.Subcategory.Proofs

example : type_of% @TensorCat.exists_isTCSep_isGreatest := @TensorCat.exists_isTCSep_isGreatest_proved
#print axioms TensorCat.exists_isTCSep_isGreatest_proved
