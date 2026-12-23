/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.GPPV.Conjecture.Statements
import Canon.GPPV.Conjecture.Proofs

example : type_of% @Manifold3.exists_series_sum_radialLimit_eq_wrt := @Manifold3.exists_series_sum_radialLimit_eq_wrt_proved
#print axioms Manifold3.exists_series_sum_radialLimit_eq_wrt_proved
