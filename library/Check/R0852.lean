/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RepresentationTheory.QuantumGroup.SixJ.Asymptotic.Statements
import Canon.RepresentationTheory.QuantumGroup.SixJ.Asymptotic.Proofs.Volume

example : type_of% @QuantumGroup.tendsto_log_sixJLeadingAbs := @QuantumGroup.tendsto_log_sixJLeadingAbs_proved
#print axioms QuantumGroup.tendsto_log_sixJLeadingAbs_proved
