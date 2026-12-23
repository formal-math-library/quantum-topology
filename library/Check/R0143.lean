/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hyperbolic.DehnSurgery.Statements
import Canon.Hyperbolic.DehnSurgery.Proofs.VolumeDecreases

example : type_of% @Hyperbolic.volume_lt_of_isDehnFilling := @Hyperbolic.volume_lt_of_isDehnFilling_proved
#print axioms Hyperbolic.volume_lt_of_isDehnFilling_proved
