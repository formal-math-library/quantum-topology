/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.EulerStructure.MaximalAbelianTorsion.Statements
import Canon.EulerStructure.MaximalAbelianTorsion.Proofs

example : type_of% @Topology.CWComplex.isMaximalAbelianTorsion_mem_fractionFiltration := @Topology.CWComplex.isMaximalAbelianTorsion_mem_fractionFiltration_proved
#print axioms Topology.CWComplex.isMaximalAbelianTorsion_mem_fractionFiltration_proved
