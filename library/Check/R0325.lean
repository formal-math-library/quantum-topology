/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Slope.Cabling.Statements
import Canon.Slope.Cabling.Proofs.IteratedTorus

example : type_of% @Slope.slope_conjectures_iteratedTorusKnot := @Slope.slope_conjectures_iteratedTorusKnot_proved
#print axioms Slope.slope_conjectures_iteratedTorusKnot_proved
