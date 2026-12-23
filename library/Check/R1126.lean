/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RepresentationTheory.QuantumGroup.SixJ.Unitary.Statements
import Canon.RepresentationTheory.QuantumGroup.SixJ.Unitary.Proofs.TaylorWoodward

example : type_of% @QuantumGroup.unitarySixJ_taylorWoodward := @QuantumGroup.unitarySixJ_taylorWoodward_proved
#print axioms QuantumGroup.unitarySixJ_taylorWoodward_proved
