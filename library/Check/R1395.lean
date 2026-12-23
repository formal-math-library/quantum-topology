/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.GromovNorm.Statements
import Canon.Manifold3.GromovNorm.Proofs

example : type_of% @Manifold3.simplicialVolume_eq_zero_of_seifertFibration := @Manifold3.simplicialVolume_eq_zero_of_seifertFibration_proved
#print axioms Manifold3.simplicialVolume_eq_zero_of_seifertFibration_proved
