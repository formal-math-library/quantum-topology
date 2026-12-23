/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.SemisimpleFrobenius.Statements
import Canon.QuantumGroup.SemisimpleFrobenius.Proofs.Kernel

example : type_of% @QuantumGroup.CartanDatum.isNormal_smallQuantumGroup_and_ker_quantumFrobenius := @QuantumGroup.CartanDatum.isNormal_smallQuantumGroup_and_ker_quantumFrobenius_proved
#print axioms QuantumGroup.CartanDatum.isNormal_smallQuantumGroup_and_ker_quantumFrobenius_proved
