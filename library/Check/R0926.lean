/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.Woronowicz.Statements
import Canon.QuantumGroup.Woronowicz.Proofs.Haar

example : type_of% @CompactMatrixQuantumGroup.existsUnique_isHaarState := @CompactMatrixQuantumGroup.existsUnique_isHaarState_proved
#print axioms CompactMatrixQuantumGroup.existsUnique_isHaarState_proved
