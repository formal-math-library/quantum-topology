/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RingTheory.Bialgebra.ExtAlgebra.Statements
import Canon.RingTheory.Bialgebra.ExtAlgebra.Proofs.Pointed

example : type_of% @Bialgebra.finiteType_cohomologyAlgebra_of_isPointed := @Bialgebra.finiteType_cohomologyAlgebra_of_isPointed_proved
#print axioms Bialgebra.finiteType_cohomologyAlgebra_of_isPointed_proved
