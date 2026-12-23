/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumInvariant.Statements
import Canon.QuantumInvariant.Proofs.Integrality

example : type_of% @WRT.Lie.mem_adjoin_and_isIntegral_of_isValueAt := @WRT.Lie.mem_adjoin_and_isIntegral_of_isValueAt_proved
#print axioms WRT.Lie.mem_adjoin_and_isIntegral_of_isValueAt_proved
