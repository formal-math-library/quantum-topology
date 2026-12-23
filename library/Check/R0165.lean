/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumTrace.HiattChange.Statements
import Canon.QuantumTrace.HiattChange.Proofs

example : type_of% @Skein.exists_isQuantumTrace_isHiattChange_apply := @Skein.exists_isQuantumTrace_isHiattChange_apply_proved
#print axioms Skein.exists_isQuantumTrace_isHiattChange_apply_proved
