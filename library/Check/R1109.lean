/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.SpinRefinement.Statements
import Canon.WRT.SpinRefinement.Proofs

example : type_of% @WRT.kirbyMelvin_spin_decomposition := @WRT.kirbyMelvin_spin_decomposition_proved
#print axioms WRT.kirbyMelvin_spin_decomposition_proved
