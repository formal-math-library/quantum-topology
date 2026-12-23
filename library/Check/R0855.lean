/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Quantum.TorusTopologicalOrder.Statements
import Canon.Quantum.TorusTopologicalOrder.Proofs

example : type_of% @Quantum.torusModel_uniformGapStability := @Quantum.torusModel_uniformGapStability_proved
#print axioms Quantum.torusModel_uniformGapStability_proved
