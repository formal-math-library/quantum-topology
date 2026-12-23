/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Quantum.Lattice.SPTIndex.Statements
import Canon.Quantum.Lattice.SPTIndex.Proofs.Existence

example : type_of% @Quantum.Lattice.IsQuasiLocalAlgebra.exists_index_of_isSplit := @Quantum.Lattice.IsQuasiLocalAlgebra.exists_index_of_isSplit_proved
#print axioms Quantum.Lattice.IsQuasiLocalAlgebra.exists_index_of_isSplit_proved
