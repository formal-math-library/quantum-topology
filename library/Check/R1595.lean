/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.SliceRibbon.Statements
import Canon.Knot.SliceRibbon.Proofs

example : type_of% @Knot.isSlice_iff_isRibbonKnot_of_isPretzel := @Knot.isSlice_iff_isRibbonKnot_of_isPretzel_proved
#print axioms Knot.isSlice_iff_isRibbonKnot_of_isPretzel_proved
