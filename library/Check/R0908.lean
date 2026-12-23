/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.MilnorMu.Statements
import Canon.Knot.MilnorMu.Proofs.Concordance

example : type_of% @Knot.milnorMu_of_concordant := @Knot.milnorMu_of_concordant_proved
#print axioms Knot.milnorMu_of_concordant_proved
