/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.MilnorMu.Statements
import Canon.Knot.MilnorMu.Proofs.LinkHomotopy

example : type_of% @Knot.milnorMu_of_linkHomotopic := @Knot.milnorMu_of_linkHomotopic_proved
#print axioms Knot.milnorMu_of_linkHomotopic_proved
