/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.Unified.Statements
import Canon.WRT.Unified.Proofs.CyclotomicExpansion

example : type_of% @WRT.exists_cyclotomic_expansion_of_isOhtsukiSeries := @WRT.exists_cyclotomic_expansion_of_isOhtsukiSeries_proved
#print axioms WRT.exists_cyclotomic_expansion_of_isOhtsukiSeries_proved
