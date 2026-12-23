/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DerivedGeometry.ClosedSupport.Statements
import Canon.DerivedGeometry.ClosedSupport.Proofs

example : type_of% @DerivedGeometry.dmodules_supported_on_closed := @DerivedGeometry.dmodules_supported_on_closed_proved
#print axioms DerivedGeometry.dmodules_supported_on_closed_proved
