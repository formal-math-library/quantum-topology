/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumTeichmuller.KashaevFlip.Statements
import Canon.QuantumTeichmuller.KashaevFlip.Proofs

example : type_of% @Kashaev.flip_unitary_and_pentagon := @Kashaev.flip_unitary_and_pentagon_proved
#print axioms Kashaev.flip_unitary_and_pentagon_proved
