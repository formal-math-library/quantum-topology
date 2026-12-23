/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FiniteGauge.PathIntegral.Statements
import Canon.FiniteGauge.PathIntegral.Proofs

example : type_of% @FiniteGauge.exists_tqft_pathIntegral := @FiniteGauge.exists_tqft_pathIntegral_proved
#print axioms FiniteGauge.exists_tqft_pathIntegral_proved
