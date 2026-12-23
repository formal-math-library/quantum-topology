/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.SchurWeyl.Statements
import Canon.QuantumGroup.SchurWeyl.Proofs.DoubleCentralizer

example : type_of% @QuantumGroup.jimboRMatrix_hecke := @QuantumGroup.jimboRMatrix_hecke_proved
#print axioms QuantumGroup.jimboRMatrix_hecke_proved
