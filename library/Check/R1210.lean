/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TuraevViro.LinkComplement.Statements
import Canon.TuraevViro.LinkComplement.Proofs.Borromean

example : type_of% @TuraevViro.tendsto_log_invariantSO3_borromeanRingsComplement := @TuraevViro.tendsto_log_invariantSO3_borromeanRingsComplement_proved
#print axioms TuraevViro.tendsto_log_invariantSO3_borromeanRingsComplement_proved
