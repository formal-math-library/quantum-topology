/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.FiniteType.Filtrations.Statements
import Canon.Manifold3.FiniteType.Filtrations.Proofs.DegreeThree

example : type_of% @Manifold3.iSup_asFiltration_blocks_of_three := @Manifold3.iSup_asFiltration_blocks_of_three_proved
#print axioms Manifold3.iSup_asFiltration_blocks_of_three_proved
