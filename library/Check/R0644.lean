/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Quantum.CubicCode.Statements
import Canon.Quantum.CubicCode.Proofs.LogicalQubits

example : type_of% @Quantum.CubicCode.numLogicalQubits := @Quantum.CubicCode.numLogicalQubits_proved
#print axioms Quantum.CubicCode.numLogicalQubits_proved
