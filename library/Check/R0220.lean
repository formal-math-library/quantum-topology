/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.GlobalDim.Statements
import Canon.TensorCat.GlobalDim.Proofs

example : type_of% @TensorCat.globalDim_ne_zero := @TensorCat.globalDim_ne_zero_proved
#print axioms TensorCat.globalDim_ne_zero_proved
