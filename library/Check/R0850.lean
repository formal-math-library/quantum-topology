/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.PerturbativeInvariant.Statements
import Canon.WRT.PerturbativeInvariant.Proofs.SlTwoWeight

example : type_of% @WRT.slWeightSeries_two_eq_perturbativeSeries := @WRT.slWeightSeries_two_eq_perturbativeSeries_proved
#print axioms WRT.slWeightSeries_two_eq_perturbativeSeries_proved
