/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ChernSimons.SeifertGaussian.Statements
import Canon.ChernSimons.SeifertGaussian.Proofs

example : type_of% @ChernSimons.slWeightSeries_two_seifert := @ChernSimons.slWeightSeries_two_seifert_proved
#print axioms ChernSimons.slWeightSeries_two_seifert_proved
