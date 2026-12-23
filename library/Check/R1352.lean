/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumTeichmuller.TeichmullerTQFT.Statements
import Canon.QuantumTeichmuller.TeichmullerTQFT.Proofs

example : type_of% @QuantumTeichmuller.partitionFunction_pachner_gauge := @QuantumTeichmuller.partitionFunction_pachner_gauge_proved
#print axioms QuantumTeichmuller.partitionFunction_pachner_gauge_proved
