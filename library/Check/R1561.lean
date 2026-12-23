/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.DoublyPrimitive.Statements
import Canon.Knot.DoublyPrimitive.Proofs.KnotFloer

example : type_of% @Knot.exists_isDoublyPrimitive_surgery_gridHomology := @Knot.exists_isDoublyPrimitive_surgery_gridHomology_proved
#print axioms Knot.exists_isDoublyPrimitive_surgery_gridHomology_proved
