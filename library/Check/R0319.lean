/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Slope.Adequate.Statements
import Canon.Slope.Adequate.Proofs.JonesSlopes

example : type_of% @Slope.jonesSlopes_of_adequate_knot := @Slope.jonesSlopes_of_adequate_knot_proved
#print axioms Slope.jonesSlopes_of_adequate_knot_proved
