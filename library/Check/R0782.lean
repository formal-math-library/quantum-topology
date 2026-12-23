/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.FreeOrthogonal.Statements
import Canon.QuantumGroup.FreeOrthogonal.Proofs.FusionRules

example : type_of% @CompactMatrixQuantumGroup.freeOrthogonal_fusion_rules := @CompactMatrixQuantumGroup.freeOrthogonal_fusion_rules_proved
#print axioms CompactMatrixQuantumGroup.freeOrthogonal_fusion_rules_proved
