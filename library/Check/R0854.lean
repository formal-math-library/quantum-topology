/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RepresentationTheory.QuantumGroup.SixJ.Asymptotic.Statements
import Canon.RepresentationTheory.QuantumGroup.SixJ.Asymptotic.Proofs.Growth

example : type_of% @QuantumGroup.sixJMagnitude_growth_le := @QuantumGroup.sixJMagnitude_growth_le_proved
#print axioms QuantumGroup.sixJMagnitude_growth_le_proved
