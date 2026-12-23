/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.StateSurfaceGuts.Statements
import Canon.Knot.StateSurfaceGuts.Proofs.Penultimate

example : type_of% @Knot.negEulerCharacteristic_guts_add_complexDiscNumber := @Knot.negEulerCharacteristic_guts_add_complexDiscNumber_proved
#print axioms Knot.negEulerCharacteristic_guts_add_complexDiscNumber_proved
