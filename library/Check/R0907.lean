/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.MilnorMu.Statements
import Canon.Knot.MilnorMu.Proofs.Isotopy

example : type_of% @Knot.milnorMu_of_orderedLinkAmbientIsotopic := @Knot.milnorMu_of_orderedLinkAmbientIsotopic_proved
#print axioms Knot.milnorMu_of_orderedLinkAmbientIsotopic_proved
