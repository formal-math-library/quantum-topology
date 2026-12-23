/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.JonesApproximation.Statements
import Canon.JonesApproximation.Proofs

example : type_of% @JonesApproximation.inBQP_normalized_jones_plat := @JonesApproximation.inBQP_normalized_jones_plat_proved
#print axioms JonesApproximation.inBQP_normalized_jones_plat_proved
