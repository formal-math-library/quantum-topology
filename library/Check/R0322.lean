/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Slope.Cable.Statements
import Canon.Slope.Cable.Proofs

example : type_of% @Slope.slope_conjectures_cable := @Slope.slope_conjectures_cable_proved
#print axioms Slope.slope_conjectures_cable_proved
