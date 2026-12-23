/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.SemisimpleFrobenius.Statements
import Canon.QuantumGroup.SemisimpleFrobenius.Proofs.Existence

example : type_of% @QuantumGroup.CartanDatum.exists_surjective_isQuantumFrobenius := @QuantumGroup.CartanDatum.exists_surjective_isQuantumFrobenius_proved
#print axioms QuantumGroup.CartanDatum.exists_surjective_isQuantumFrobenius_proved
