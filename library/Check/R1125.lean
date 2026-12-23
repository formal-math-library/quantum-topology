/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RepresentationTheory.QuantumGroup.SixJ.Unitary.Statements
import Canon.RepresentationTheory.QuantumGroup.SixJ.Unitary.Proofs.PonzanoRegge

example : type_of% @QuantumGroup.wignerSixJ_ponzanoRegge := @QuantumGroup.wignerSixJ_ponzanoRegge_proved
#print axioms QuantumGroup.wignerSixJ_ponzanoRegge_proved
