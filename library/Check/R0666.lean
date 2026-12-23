/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Anyon.MeasurementOnly.Statements
import Canon.Anyon.MeasurementOnly.Proofs.Braiding

example : type_of% @Anyon.measurement_generated_braiding := @Anyon.measurement_generated_braiding_proved
#print axioms Anyon.measurement_generated_braiding_proved
