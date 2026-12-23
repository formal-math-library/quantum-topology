/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.QuantumWeylGroup.Statements
import Canon.QuantumGroup.QuantumWeylGroup.Proofs.BraidRelations

example : type_of% @QuantumGroup.Uq.quantumWeylT_braid_relations := @QuantumGroup.Uq.quantumWeylT_braid_relations_proved
#print axioms QuantumGroup.Uq.quantumWeylT_braid_relations_proved
