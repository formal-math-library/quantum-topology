/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TuraevViro.FigureEightGrowth.Statements
import Canon.TuraevViro.FigureEightGrowth.Proofs

example : type_of% @TuraevViro.tendsto_log_invariant_figureEight := @TuraevViro.tendsto_log_invariant_figureEight_proved
#print axioms TuraevViro.tendsto_log_invariant_figureEight_proved
