/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.MarkedSurface.ClusterComplexIso.Statements
import Canon.MarkedSurface.ClusterComplexIso.Proofs.OncePunctured

example : type_of% @MarkedSurface.clusterComplex_iso_arcComplex_of_oncePunctured := @MarkedSurface.clusterComplex_iso_arcComplex_of_oncePunctured_proved
#print axioms MarkedSurface.clusterComplex_iso_arcComplex_of_oncePunctured_proved
