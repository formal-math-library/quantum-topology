/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Jacobi.KnotCorrectedSeries.Universality.Statements
import Canon.Jacobi.KnotCorrectedSeries.Universality.Proofs.Universal

example : type_of% @Jacobi.oneTermPart_anomalyCorrectedSeries_universal := @Jacobi.oneTermPart_anomalyCorrectedSeries_universal_proved
#print axioms Jacobi.oneTermPart_anomalyCorrectedSeries_universal_proved
