/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur.Statements
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur.Proofs.Cauchy

example : type_of% @Hopf.prime_dvd_finrank_iff_dvd_exponent := @Hopf.prime_dvd_finrank_iff_dvd_exponent_proved
#print axioms Hopf.prime_dvd_finrank_iff_dvd_exponent_proved
