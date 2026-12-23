/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Quantum.ProtectedGates.Statements
import Canon.Quantum.ProtectedGates.Proofs.TwoDimensional

example : type_of% @Quantum.bravyiKoenig_two_dimensional := @Quantum.bravyiKoenig_two_dimensional_proved
#print axioms Quantum.bravyiKoenig_two_dimensional_proved
