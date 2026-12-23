/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.Condensation.Statements
import Canon.TensorCat.Condensation.Proofs.GlobalDim

example : type_of% @TensorCat.premodularDim_localMod_of_isCondensable := @TensorCat.premodularDim_localMod_of_isCondensable_proved
#print axioms TensorCat.premodularDim_localMod_of_isCondensable_proved
