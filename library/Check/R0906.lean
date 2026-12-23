/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.MilnorMu.Statements
import Canon.Knot.MilnorMu.Proofs.WellDefined

example : type_of% @Knot.milnorMu_well_defined := @Knot.milnorMu_well_defined_proved
#print axioms Knot.milnorMu_well_defined_proved
