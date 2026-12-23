/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumHyperbolic.StateSum.Statements
import Canon.QuantumHyperbolic.StateSum.Proofs.Invariance

example : type_of% @QuantumHyperbolic.stateSum_invariant := @QuantumHyperbolic.stateSum_invariant_proved
#print axioms QuantumHyperbolic.stateSum_invariant_proved
