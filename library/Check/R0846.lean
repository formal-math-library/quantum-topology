/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.SliceVanishing.Statements
import Canon.Khovanov.SliceVanishing.Proofs

example : type_of% @Knot.rasmussenInvariant_eq_zero_of_isSlice := @Knot.rasmussenInvariant_eq_zero_of_isSlice_proved
#print axioms Knot.rasmussenInvariant_eq_zero_of_isSlice_proved
