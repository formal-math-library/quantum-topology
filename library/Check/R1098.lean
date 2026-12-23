/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.LevineTristram.Statements
import Canon.Knot.LevineTristram.Proofs.Concordance

example : type_of% @Knot.levineTristram_concordance_invariance := @Knot.levineTristram_concordance_invariance_proved
#print axioms Knot.levineTristram_concordance_invariance_proved
