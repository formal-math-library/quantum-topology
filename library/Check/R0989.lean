/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RingTheory.HopfAlgebra.SweedlerPower.Statements
import Canon.RingTheory.HopfAlgebra.SweedlerPower.Proofs.CubeBound

example : type_of% @Hopf.exists_sweedlerPower_eq_counit_and_exponent_dvd_finrank_cube := @Hopf.exists_sweedlerPower_eq_counit_and_exponent_dvd_finrank_cube_proved
#print axioms Hopf.exists_sweedlerPower_eq_counit_and_exponent_dvd_finrank_cube_proved
