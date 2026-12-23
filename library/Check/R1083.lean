/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Homfly.TorusSkein.Statements
import Canon.Homfly.TorusSkein.Proofs

example : type_of% @Homfly.TorusAlgebra.exists_algEquiv_diagonalAlgebra := @Homfly.TorusAlgebra.exists_algEquiv_diagonalAlgebra_proved
#print axioms Homfly.TorusAlgebra.exists_algEquiv_diagonalAlgebra_proved
