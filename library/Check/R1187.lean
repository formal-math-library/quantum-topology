/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FurtherNotions.PlumbedRadialLimit.Statements
import Canon.FurtherNotions.PlumbedRadialLimit.Proofs.RadialLimit

example : type_of% @Plumbing.Graph.exists_tendsto_sum_zhatFunction_wrtValue := @Plumbing.Graph.exists_tendsto_sum_zhatFunction_wrtValue_proved
#print axioms Plumbing.Graph.exists_tendsto_sum_zhatFunction_wrtValue_proved
