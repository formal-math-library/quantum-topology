/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TuraevViro.GromovNorm.Statements
import Canon.TuraevViro.GromovNorm.Proofs

example : type_of% @TuraevViro.two_mul_v3_le_lowerGrowthRate := @TuraevViro.two_mul_v3_le_lowerGrowthRate_proved
#print axioms TuraevViro.two_mul_v3_le_lowerGrowthRate_proved
