/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur.Statements
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur.Proofs.Indicator

example : type_of% @Hopf.frobeniusSchurIndicator_two_eq_zero_iff := @Hopf.frobeniusSchurIndicator_two_eq_zero_iff_proved
#print axioms Hopf.frobeniusSchurIndicator_two_eq_zero_iff_proved
