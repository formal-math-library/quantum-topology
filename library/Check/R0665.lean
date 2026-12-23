/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Anyon.MeasurementOnly.Statements
import Canon.Anyon.MeasurementOnly.Proofs.Teleportation

example : type_of% @Anyon.anyonic_teleportation := @Anyon.anyonic_teleportation_proved
#print axioms Anyon.anyonic_teleportation_proved
