/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Gauge.AsymptoticExpansion.Statements
import Canon.Gauge.AsymptoticExpansion.Proofs.Seifert

example : type_of% @Gauge.tendsto_wittenValue_sub_semiclassical_of_seifertFibration := @Gauge.tendsto_wittenValue_sub_semiclassical_of_seifertFibration_proved
#print axioms Gauge.tendsto_wittenValue_sub_semiclassical_of_seifertFibration_proved
