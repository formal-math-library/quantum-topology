/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumTrace.Trace.Statements
import Canon.QuantumTrace.Trace.Proofs.Family

example : type_of% @Skein.exists_algHom_balancedFraction_isClassicalTrace := @Skein.exists_algHom_balancedFraction_isClassicalTrace_proved
#print axioms Skein.exists_algHom_balancedFraction_isClassicalTrace_proved
