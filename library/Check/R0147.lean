/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hyperbolic.VolumeConvergence.Statements
import Canon.Hyperbolic.VolumeConvergence.Proofs

example : type_of% @Hyperbolic.volume_dehnFilling_near_of_slopeLength := @Hyperbolic.volume_dehnFilling_near_of_slopeLength_proved
#print axioms Hyperbolic.volume_dehnFilling_near_of_slopeLength_proved
