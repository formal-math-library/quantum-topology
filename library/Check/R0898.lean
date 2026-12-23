/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.QuantumWeylGroup.Statements
import Canon.QuantumGroup.QuantumWeylGroup.Proofs.Coproduct

example : type_of% @QuantumGroup.Uq.quantumWeylOperator_coproduct := @QuantumGroup.Uq.quantumWeylOperator_coproduct_proved
#print axioms QuantumGroup.Uq.quantumWeylOperator_coproduct_proved
