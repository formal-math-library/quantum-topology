/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.PBW.Statements
import Canon.QuantumGroup.PBW.Proofs.DividedPowers

example : type_of% @QuantumGroup.pbw_basis_dividedPowers := @QuantumGroup.pbw_basis_dividedPowers_proved
#print axioms QuantumGroup.pbw_basis_dividedPowers_proved
