/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumInvariant.MOO.Statements
import Canon.QuantumInvariant.MOO.Proofs.Invariance

example : type_of% @MurakamiOhtsukiOkada.normalisedGaussSum_invariant := @MurakamiOhtsukiOkada.normalisedGaussSum_invariant_proved
#print axioms MurakamiOhtsukiOkada.normalisedGaussSum_invariant_proved
