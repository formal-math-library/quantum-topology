/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Arnold.Statements
import Canon.Braid.Arnold.Proofs

example : type_of% @Braid.arnoldAlgebra_equiv_cohomologyRing := @Braid.arnoldAlgebra_equiv_cohomologyRing_proved
#print axioms Braid.arnoldAlgebra_equiv_cohomologyRing_proved
