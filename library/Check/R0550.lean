/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.Unified.Statements
import Canon.WRT.Unified.Proofs.HabiroRing

example : type_of% @WRT.exists_habiroRing_forall_isValue_iff_eq_eval := @WRT.exists_habiroRing_forall_isValue_iff_eq_eval_proved
#print axioms WRT.exists_habiroRing_forall_isValue_iff_eq_eval_proved
