/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Quantum.KitaevMapEntropy.Statements
import Canon.Quantum.KitaevMapEntropy.Proofs

example : type_of% @CombinatorialMapB.quantumDouble_topologicalEntanglementEntropy := @CombinatorialMapB.quantumDouble_topologicalEntanglementEntropy_proved
#print axioms CombinatorialMapB.quantumDouble_topologicalEntanglementEntropy_proved
