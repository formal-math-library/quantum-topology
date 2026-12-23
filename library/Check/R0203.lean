/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Jacobi.VogelModule.Statements
import Canon.Jacobi.VogelModule.Proofs

example : type_of% @Jacobi.connSubmodule_vogelAlgebra_moduleAlgebra := @Jacobi.connSubmodule_vogelAlgebra_moduleAlgebra_proved
#print axioms Jacobi.connSubmodule_vogelAlgebra_moduleAlgebra_proved
