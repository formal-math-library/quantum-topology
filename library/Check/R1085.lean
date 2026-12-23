/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Homfly.SolidTorusSkein.Statements
import Canon.Homfly.SolidTorusSkein.Proofs

example : type_of% @Homfly.FramedAnnulus.torusAlgebra_action := @Homfly.FramedAnnulus.torusAlgebra_action_proved
#print axioms Homfly.FramedAnnulus.torusAlgebra_action_proved
