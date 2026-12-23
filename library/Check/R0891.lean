/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hopf.FRT.Statements
import Canon.Hopf.FRT.Proofs

example : type_of% @FRTBialgebra.existsUnique_comul_counit := @FRTBialgebra.existsUnique_comul_counit_proved
#print axioms FRTBialgebra.existsUnique_comul_counit_proved
