/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Quantum.TorusTopologicalOrder.Statements
import Canon.Quantum.TorusTopologicalOrder.Proofs

example : type_of% @Quantum.torusModel_groundSplitting_le := @Quantum.torusModel_groundSplitting_le_proved
#print axioms Quantum.torusModel_groundSplitting_le_proved
