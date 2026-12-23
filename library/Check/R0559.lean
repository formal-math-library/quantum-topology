/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TuraevViro.StateSum.Statements
import Canon.TuraevViro.StateSum.Proofs

example : type_of% @TuraevViro.turaevViro_eq_sum_sixJ := @TuraevViro.turaevViro_eq_sum_sixJ_proved
#print axioms TuraevViro.turaevViro_eq_sum_sixJ_proved
