/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FurtherTheorems.HopfExponent.Statements
import Canon.FurtherTheorems.HopfExponent.Proofs.CubeBound

example : type_of% @FurtherTheorems.exponent_dvd_finrank_cube := @FurtherTheorems.exponent_dvd_finrank_cube_proved
#print axioms FurtherTheorems.exponent_dvd_finrank_cube_proved
