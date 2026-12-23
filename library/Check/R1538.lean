/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Gauge.AxelrodSinger.Statements
import Canon.Gauge.AxelrodSinger.Proofs

example : type_of% @Gauge.exists_loopContribution_anomaly := @Gauge.exists_loopContribution_anomaly_proved
#print axioms Gauge.exists_loopContribution_anomaly_proved
