/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hopf.DrinfeldDoubleProperties.Statements
import Canon.Hopf.DrinfeldDoubleProperties.Proofs

example : type_of% @Hopf.DrinfeldDouble.exists_hopfAlgebra_isUniversalRMatrix := @Hopf.DrinfeldDouble.exists_hopfAlgebra_isUniversalRMatrix_proved
#print axioms Hopf.DrinfeldDouble.exists_hopfAlgebra_isUniversalRMatrix_proved
