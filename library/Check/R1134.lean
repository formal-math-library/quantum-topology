/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ToricCode.EntanglementEntropy.Statements
import Canon.ToricCode.EntanglementEntropy.Proofs

example : type_of% @ToricCode.topologicalEntanglementEntropy := @ToricCode.topologicalEntanglementEntropy_proved
#print axioms ToricCode.topologicalEntanglementEntropy_proved
