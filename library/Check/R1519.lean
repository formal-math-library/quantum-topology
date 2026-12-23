/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TuraevViro.GromovNorm.Statements
import Canon.TuraevViro.GromovNorm.Proofs.Growth

example : type_of% @TuraevViro.exists_upperGrowthRate_le_mul_simplicialVolume := @TuraevViro.exists_upperGrowthRate_le_mul_simplicialVolume_proved
#print axioms TuraevViro.exists_upperGrowthRate_le_mul_simplicialVolume_proved
