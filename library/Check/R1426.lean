/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Jacobi.KnotCorrectedSeries.Statements
import Canon.Jacobi.KnotCorrectedSeries.Proofs.Invariance

example : type_of% @Jacobi.anomalyCorrectedSeries_eq_of_isotopicB := @Jacobi.anomalyCorrectedSeries_eq_of_isotopicB_proved
#print axioms Jacobi.anomalyCorrectedSeries_eq_of_isotopicB_proved
