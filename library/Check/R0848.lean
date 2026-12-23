/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.PerturbativeInvariant.Statements
import Canon.WRT.PerturbativeInvariant.Proofs

example : type_of% @WRT.exists_isRationalOhtsukiSeries := @WRT.exists_isRationalOhtsukiSeries_proved
#print axioms WRT.exists_isRationalOhtsukiSeries_proved
