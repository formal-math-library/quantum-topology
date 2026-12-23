/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumTeichmuller.InnerChekhovFock.Statements
import Canon.QuantumTeichmuller.InnerChekhovFock.Proofs

example : type_of% @QuantumTeichmuller.exists_innerCoordinateChange := @QuantumTeichmuller.exists_innerCoordinateChange_proved
#print axioms QuantumTeichmuller.exists_innerCoordinateChange_proved
