/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.IntegrableModule.Statements
import Canon.QuantumGroup.IntegrableModule.Proofs

example : type_of% @QuantumGroup.canonical_basis_integrable_module := @QuantumGroup.canonical_basis_integrable_module_proved
#print axioms QuantumGroup.canonical_basis_integrable_module_proved
