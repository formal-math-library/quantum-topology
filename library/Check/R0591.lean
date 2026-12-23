/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RingTheory.HopfAlgebra.LarsonSweedler.Statements
import Canon.RingTheory.HopfAlgebra.LarsonSweedler.Proofs

example : type_of% @HopfAlgebra.isSemisimpleRing_iff_counit_leftIntegral_ne_zero := @HopfAlgebra.isSemisimpleRing_iff_counit_leftIntegral_ne_zero_proved
#print axioms HopfAlgebra.isSemisimpleRing_iff_counit_leftIntegral_ne_zero_proved
