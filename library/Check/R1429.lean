/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Menasco.Statements
import Canon.Knot.Menasco.Proofs.NonSplit

example : type_of% @Knot.not_isSplitLink_of_isConnected_of_isReduced_of_isAlternating := @Knot.not_isSplitLink_of_isConnected_of_isReduced_of_isAlternating_proved
#print axioms Knot.not_isSplitLink_of_isConnected_of_isReduced_of_isAlternating_proved
