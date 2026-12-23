/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Quantum.CubicCode.Statements
import Canon.Quantum.CubicCode.Proofs.NoStrings

example : type_of% @Quantum.CubicCode.noStringsRule_absolute := @Quantum.CubicCode.noStringsRule_absolute_proved
#print axioms Quantum.CubicCode.noStringsRule_absolute_proved
