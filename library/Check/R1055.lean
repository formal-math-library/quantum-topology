/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.MarkedSurface.BandGraph.Statements
import Canon.MarkedSurface.BandGraph.Proofs

example : type_of% @MarkedSurface.bangles_basis := @MarkedSurface.bangles_basis_proved
#print axioms MarkedSurface.bangles_basis_proved
