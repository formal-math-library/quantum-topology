/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.Factorizable.Statements
import Canon.TensorCat.Factorizable.Proofs

example : type_of% @TensorCat.isNondegeneratePairing_iff_isFactorizable := @TensorCat.isNondegeneratePairing_iff_isFactorizable_proved
#print axioms TensorCat.isNondegeneratePairing_iff_isFactorizable_proved
