/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.ModularFactorization.Statements
import Canon.TensorCat.ModularFactorization.Proofs

example : type_of% @TensorCat.isModularSubcategory_centralizer_and_isDeligneProduct := @TensorCat.isModularSubcategory_centralizer_and_isDeligneProduct_proved
#print axioms TensorCat.isModularSubcategory_centralizer_and_isDeligneProduct_proved
