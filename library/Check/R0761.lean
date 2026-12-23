/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.PlanarAlgebra.AnnularTL.CellModule.Statements
import Canon.PlanarAlgebra.AnnularTL.CellModule.Proofs

example : type_of% @AnnularTL.exists_cellModule_surjection := @AnnularTL.exists_cellModule_surjection_proved
#print axioms AnnularTL.exists_cellModule_surjection_proved
