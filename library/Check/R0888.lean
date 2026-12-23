/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.HumphriesSystem.Statements
import Canon.Surface.HumphriesSystem.Proofs

example : type_of% @Surface.exists_closure_dehnTwists_eq_top := @Surface.exists_closure_dehnTwists_eq_top_proved
#print axioms Surface.exists_closure_dehnTwists_eq_top_proved
