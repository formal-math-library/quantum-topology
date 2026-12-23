/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DehnSurgery.LensSpaceRealization.Statements
import Canon.DehnSurgery.LensSpaceRealization.Proofs.IntegralHFK

example : type_of% @Knot.exists_isDoublyPrimitive_surgery_integralHFK := @Knot.exists_isDoublyPrimitive_surgery_integralHFK_proved
#print axioms Knot.exists_isDoublyPrimitive_surgery_integralHFK_proved
