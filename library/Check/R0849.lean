/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.PerturbativeInvariant.Statements
import Canon.WRT.PerturbativeInvariant.Proofs.Uniqueness

example : type_of% @WRT.isRationalOhtsukiSeries_unique := @WRT.isRationalOhtsukiSeries_unique_proved
#print axioms WRT.isRationalOhtsukiSeries_unique_proved
