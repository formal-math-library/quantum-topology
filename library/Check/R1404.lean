/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumHyperbolic.StateSum.Statements
import Canon.QuantumHyperbolic.StateSum.Proofs

example : type_of% @QuantumHyperbolic.exists_dTriangulation := @QuantumHyperbolic.exists_dTriangulation_proved
#print axioms QuantumHyperbolic.exists_dTriangulation_proved
