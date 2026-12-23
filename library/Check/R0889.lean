/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.HumphriesSystem.Statements
import Canon.Surface.HumphriesSystem.Proofs

example : type_of% @Surface.closure_humphriesTwists_eq_top := @Surface.closure_humphriesTwists_eq_top_proved
#print axioms Surface.closure_humphriesTwists_eq_top_proved
