/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.Unified.Statements
import Canon.WRT.Unified.Proofs.Integrality

example : type_of% @WRT.exists_mem_adjoin_forall_isValue_iff := @WRT.exists_mem_adjoin_forall_isValue_iff_proved
#print axioms WRT.exists_mem_adjoin_forall_isValue_iff_proved
