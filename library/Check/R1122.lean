/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.LarsenWang.Statements
import Canon.WRT.LarsenWang.Proofs.Irreducible

example : type_of% @WRT.irreducible_so3QuantumRepresentation := @WRT.irreducible_so3QuantumRepresentation_proved
#print axioms WRT.irreducible_so3QuantumRepresentation_proved
