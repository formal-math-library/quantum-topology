/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.Factorizable.Statements
import Canon.TensorCat.Factorizable.Proofs

example : type_of% @TensorCat.isWeaklyFactorizablePairing_iff_hasTrivialMugerCenter := @TensorCat.isWeaklyFactorizablePairing_iff_hasTrivialMugerCenter_proved
#print axioms TensorCat.isWeaklyFactorizablePairing_iff_hasTrivialMugerCenter_proved
