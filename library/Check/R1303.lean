/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Quantum.Lattice.PlanarIndex.Statements
import Canon.Quantum.Lattice.PlanarIndex.Proofs

example : type_of% @Quantum.Lattice.IsQuasiLocalAlgebra.exists_planarIndex := @Quantum.Lattice.IsQuasiLocalAlgebra.exists_planarIndex_proved
#print axioms Quantum.Lattice.IsQuasiLocalAlgebra.exists_planarIndex_proved
