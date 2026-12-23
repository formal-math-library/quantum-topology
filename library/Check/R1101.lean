/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.SameModularData.Statements
import Canon.TensorCat.SameModularData.Proofs

example : type_of% @TensorCat.exists_haveSameModularData_not_isBraidedEquivalent := @TensorCat.exists_haveSameModularData_not_isBraidedEquivalent_proved
#print axioms TensorCat.exists_haveSameModularData_not_isBraidedEquivalent_proved
