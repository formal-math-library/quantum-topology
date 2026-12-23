/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.JonesApproximation.Statements
import Canon.JonesApproximation.Proofs

example : type_of% @JonesApproximation.isBQPComplete_jones_plat := @JonesApproximation.isBQPComplete_jones_plat_proved
#print axioms JonesApproximation.isBQPComplete_jones_plat_proved
