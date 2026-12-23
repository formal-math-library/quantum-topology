/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.Woronowicz.Statements
import Canon.QuantumGroup.Woronowicz.Proofs.SUq

example : type_of% @CompactMatrixQuantumGroup.suq_isCompactMatrixQuantumGroup := @CompactMatrixQuantumGroup.suq_isCompactMatrixQuantumGroup_proved
#print axioms CompactMatrixQuantumGroup.suq_isCompactMatrixQuantumGroup_proved
