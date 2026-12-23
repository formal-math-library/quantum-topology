/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.Condensation.Statements
import Canon.TensorCat.Condensation.Proofs.DrinfeldCentre

example : type_of% @TensorCat.isDeligneProduct_drinfeldCenter_rightMod := @TensorCat.isDeligneProduct_drinfeldCenter_rightMod_proved
#print axioms TensorCat.isDeligneProduct_drinfeldCenter_rightMod_proved
