/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TuraevViro.GromovNorm.Statements
import Canon.TuraevViro.GromovNorm.Proofs.FilledManifold

example : type_of% @TuraevViro.norm_invariantOdd_le_of_isDehnFilling := @TuraevViro.norm_invariantOdd_le_of_isDehnFilling_proved
#print axioms TuraevViro.norm_invariantOdd_le_of_isDehnFilling_proved
