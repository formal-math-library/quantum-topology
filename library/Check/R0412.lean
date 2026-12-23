/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.JonesApproximation.Statements
import Canon.JonesApproximation.Proofs

example : type_of% @JonesApproximation.isBQPHard_jones_plat_window := @JonesApproximation.isBQPHard_jones_plat_window_proved
#print axioms JonesApproximation.isBQPHard_jones_plat_window_proved
