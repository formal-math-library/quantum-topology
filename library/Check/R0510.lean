/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.DrinfeldCenterDim.Statements
import Canon.TensorCat.DrinfeldCenterDim.Proofs

example : type_of% @TensorCat.globalDim_drinfeldCenter := @TensorCat.globalDim_drinfeldCenter_proved
#print axioms TensorCat.globalDim_drinfeldCenter_proved
