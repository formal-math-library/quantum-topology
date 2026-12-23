/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.IntegralLattice.Statements
import Canon.WRT.IntegralLattice.Proofs.Invariance

example : type_of% @WRT.lattice_image_mappingClassOperator := @WRT.lattice_image_mappingClassOperator_proved
#print axioms WRT.lattice_image_mappingClassOperator_proved
