/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.TameReduced.Statements
import Canon.Skein.TameReduced.Proofs

example : type_of% @Skein.finite_points_and_rank_eq_of_isTame_of_isReduced := @Skein.finite_points_and_rank_eq_of_isTame_of_isReduced_proved
#print axioms Skein.finite_points_and_rank_eq_of_isTame_of_isReduced_proved
