/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Anyon.MeasurementOnly.Statements
import Canon.Anyon.MeasurementOnly.Proofs.Simulation

example : type_of% @Anyon.measurement_only_simulation := @Anyon.measurement_only_simulation_proved
#print axioms Anyon.measurement_only_simulation_proved
