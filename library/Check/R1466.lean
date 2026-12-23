/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Jacobi.KnotCorrectedSeries.Universality.Statements
import Canon.Jacobi.KnotCorrectedSeries.Universality.Proofs.Anomaly

example : type_of% @Jacobi.exists_anomaly_knotConfigurationSeries := @Jacobi.exists_anomaly_knotConfigurationSeries_proved
#print axioms Jacobi.exists_anomaly_knotConfigurationSeries_proved
