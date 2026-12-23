/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.GromovNorm.Statements
import Canon.Manifold3.GromovNorm.Proofs

example : type_of% @Manifold3.volume_eq_v3_mul_simplicialVolume := @Manifold3.volume_eq_v3_mul_simplicialVolume_proved
#print axioms Manifold3.volume_eq_v3_mul_simplicialVolume_proved
