/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.CrowellMurasugi.Statements
import Canon.Knot.CrowellMurasugi.Proofs.Breadth

example : type_of% @Knot.breadth_seifertAlexander_of_isAlternating := @Knot.breadth_seifertAlexander_of_isAlternating_proved
#print axioms Knot.breadth_seifertAlexander_of_isAlternating_proved
