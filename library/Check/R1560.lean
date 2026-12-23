/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.DoublyPrimitive.Statements
import Canon.Knot.DoublyPrimitive.Proofs.LensSpaces

example : type_of% @Knot.exists_lensSpace_surgery_iff_exists_isDoublyPrimitive := @Knot.exists_lensSpace_surgery_iff_exists_isDoublyPrimitive_proved
#print axioms Knot.exists_lensSpace_surgery_iff_exists_isDoublyPrimitive_proved
