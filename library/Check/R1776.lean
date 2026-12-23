/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DerivedGeometry.MappingPrestack.Statements
import Canon.DerivedGeometry.MappingPrestack.Proofs.MappingPrestacks

example : type_of% @DerivedGeometry.mapping_prestacks := @DerivedGeometry.mapping_prestacks_proved
#print axioms DerivedGeometry.mapping_prestacks_proved
