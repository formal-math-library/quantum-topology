/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Slope.Cabling.Statements
import Canon.Slope.Cabling.Proofs.ConnectedSum

example : type_of% @Slope.slope_conjecture_connectedSum := @Slope.slope_conjecture_connectedSum_proved
#print axioms Slope.slope_conjecture_connectedSum_proved
