/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TuraevViro.BorromeanGrowth.Statements
import Canon.TuraevViro.BorromeanGrowth.Proofs

example : type_of% @TuraevViro.tendsto_log_invariantSO3_borromeanRings := @TuraevViro.tendsto_log_invariantSO3_borromeanRings_proved
#print axioms TuraevViro.tendsto_log_invariantSO3_borromeanRings_proved
