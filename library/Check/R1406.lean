/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumHyperbolic.StateSum.Statements
import Canon.QuantumHyperbolic.StateSum.Proofs.Invariant

example : type_of% @QuantumHyperbolic.exists_quantumHyperbolicInvariant := @QuantumHyperbolic.exists_quantumHyperbolicInvariant_proved
#print axioms QuantumHyperbolic.exists_quantumHyperbolicInvariant_proved
