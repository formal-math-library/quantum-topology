/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.MarkedSurface.BandGraph.Statements
import Canon.MarkedSurface.BandGraph.Proofs.BraceletsBasis

example : type_of% @MarkedSurface.bracelets_basis := @MarkedSurface.bracelets_basis_proved
#print axioms MarkedSurface.bracelets_basis_proved
