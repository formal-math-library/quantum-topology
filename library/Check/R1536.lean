/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RingTheory.Bialgebra.ExtAlgebra.Statements
import Canon.RingTheory.Bialgebra.ExtAlgebra.Proofs.SmallQuantumGroup

example : type_of% @Bialgebra.finiteType_cohomologyAlgebra_reducedSmallQuantumGroup := @Bialgebra.finiteType_cohomologyAlgebra_reducedSmallQuantumGroup_proved
#print axioms Bialgebra.finiteType_cohomologyAlgebra_reducedSmallQuantumGroup_proved
