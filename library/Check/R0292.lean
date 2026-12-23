/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumTeichmuller.ChekhovFock.Statements
import Canon.QuantumTeichmuller.ChekhovFock.Proofs

example : type_of% @QuantumTeichmuller.existsUnique_coordinateChange := @QuantumTeichmuller.existsUnique_coordinateChange_proved
#print axioms QuantumTeichmuller.existsUnique_coordinateChange_proved
