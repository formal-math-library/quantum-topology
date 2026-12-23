/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.DiagramSkein.Statements
import Canon.Skein.DiagramSkein.Proofs.MarkedModule

example : type_of% @Skein.multicurveClass_basis_markedSkeinModule := @Skein.multicurveClass_basis_markedSkeinModule_proved
#print axioms Skein.multicurveClass_basis_markedSkeinModule_proved
