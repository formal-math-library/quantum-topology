/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.StateIntegral.Statements
import Canon.StateIntegral.Proofs.FigureEight

example : type_of% @StateIntegral.value_one_two_rational := @StateIntegral.value_one_two_rational_proved
#print axioms StateIntegral.value_one_two_rational_proved
