/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Homfly.IteratedCable.Statements
import Canon.Homfly.IteratedCable.Proofs

example : type_of% @Homfly.FramedAnnulus.exists_deformation_eval_cable := @Homfly.FramedAnnulus.exists_deformation_eval_cable_proved
#print axioms Homfly.FramedAnnulus.exists_deformation_eval_cable_proved
