/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Jacobi.KnotCorrectedSeries.Statements
import Canon.Jacobi.KnotCorrectedSeries.Proofs.Universal

example : type_of% @Jacobi.anomalyCorrectedSeries_universal := @Jacobi.anomalyCorrectedSeries_universal_proved
#print axioms Jacobi.anomalyCorrectedSeries_universal_proved
