/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.GromovNorm.Statements
import Canon.Manifold3.GromovNorm.Proofs.KnotPieces

example : type_of% @Manifold3.simplicialVolume_knotExterior_eq_sum_volume := @Manifold3.simplicialVolume_knotExterior_eq_sum_volume_proved
#print axioms Manifold3.simplicialVolume_knotExterior_eq_sum_volume_proved
