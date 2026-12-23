/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.Tame.Statements
import Canon.Skein.Tame.Proofs

example : type_of% @Skein.dimension_bounds_of_isTame := @Skein.dimension_bounds_of_isTame_proved
#print axioms Skein.dimension_bounds_of_isTame_proved
