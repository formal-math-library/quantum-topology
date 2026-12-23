/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.Condensation.Statements
import Canon.TensorCat.Condensation.Proofs.Nondegenerate

example : type_of% @TensorCat.hasTrivialMugerCenter_localMod_of_isCondensable := @TensorCat.hasTrivialMugerCenter_localMod_of_isCondensable_proved
#print axioms TensorCat.hasTrivialMugerCenter_localMod_of_isCondensable_proved
