/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.SliceRibbon.Statements
import Canon.Knot.SliceRibbon.Proofs.TwoBridge

example : type_of% @Knot.isRibbonKnot_of_isSlice_of_bridgeNumber_le_two := @Knot.isRibbonKnot_of_isSlice_of_bridgeNumber_le_two_proved
#print axioms Knot.isRibbonKnot_of_isSlice_of_bridgeNumber_le_two_proved
