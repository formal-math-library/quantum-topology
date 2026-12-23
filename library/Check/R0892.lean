/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hopf.FRT.Bialgebra.Statements
import Canon.Hopf.FRT.Bialgebra.Proofs

example : type_of% @FRTBialgebra.existsUnique_isCoquasitriangular := @FRTBialgebra.existsUnique_isCoquasitriangular_proved
#print axioms FRTBialgebra.existsUnique_isCoquasitriangular_proved
