/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RingTheory.HopfAlgebra.SweedlerPower.Statements
import Canon.RingTheory.HopfAlgebra.SweedlerPower.Proofs.Triangular

example : type_of% @Hopf.exists_sweedlerPower_eq_counit_and_exponent_dvd_finrank_of_isTriangular := @Hopf.exists_sweedlerPower_eq_counit_and_exponent_dvd_finrank_of_isTriangular_proved
#print axioms Hopf.exists_sweedlerPower_eq_counit_and_exponent_dvd_finrank_of_isTriangular_proved
