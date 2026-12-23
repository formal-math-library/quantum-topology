/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.PerturbativeInvariant.Statements
import Canon.WRT.PerturbativeInvariant.Proofs.SlWeight

example : type_of% @WRT.slWeightSeries_eq_perturbativePSUSeries := @WRT.slWeightSeries_eq_perturbativePSUSeries_proved
#print axioms WRT.slWeightSeries_eq_perturbativePSUSeries_proved
