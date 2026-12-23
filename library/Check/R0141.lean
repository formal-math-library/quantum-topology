/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hyperbolic.DehnSurgery.Statements
import Canon.Hyperbolic.DehnSurgery.Proofs

example : type_of% @Hyperbolic.dehnFilling_oneCusp := @Hyperbolic.dehnFilling_oneCusp_proved
#print axioms Hyperbolic.dehnFilling_oneCusp_proved
