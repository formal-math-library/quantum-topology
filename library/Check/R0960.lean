/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.Factorizable.Statements
import Canon.TensorCat.Factorizable.Proofs

example : type_of% @TensorCat.isFactorizable_iff_isWeaklyFactorizablePairing := @TensorCat.isFactorizable_iff_isWeaklyFactorizablePairing_proved
#print axioms TensorCat.isFactorizable_iff_isWeaklyFactorizablePairing_proved
