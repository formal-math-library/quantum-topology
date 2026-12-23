/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Quantum.CubicCode.Statements
import Canon.Quantum.CubicCode.Proofs.StabilizerCode

example : type_of% @Quantum.CubicCode.isStabilizerCode := @Quantum.CubicCode.isStabilizerCode_proved
#print axioms Quantum.CubicCode.isStabilizerCode_proved
