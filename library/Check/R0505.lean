/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.DrinfeldCenterModular.Statements
import Canon.TensorCat.DrinfeldCenterModular.Proofs

example : type_of% @TensorCat.isModular_drinfeldCenter := @TensorCat.isModular_drinfeldCenter_proved
#print axioms TensorCat.isModular_drinfeldCenter_proved
