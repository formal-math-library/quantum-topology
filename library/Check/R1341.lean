/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.StateSurfaceGuts.Statements
import Canon.Knot.StateSurfaceGuts.Proofs.AlternatingMontesinos

example : type_of% @Knot.negEulerCharacteristic_guts_of_alternating_or_montesinos := @Knot.negEulerCharacteristic_guts_of_alternating_or_montesinos_proved
#print axioms Knot.negEulerCharacteristic_guts_of_alternating_or_montesinos_proved
