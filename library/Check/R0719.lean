/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.MarkedSurface.ClusterComplexIso.Statements
import Canon.MarkedSurface.ClusterComplexIso.Proofs.Bordered

example : type_of% @MarkedSurface.clusterComplex_iso_taggedArcComplex := @MarkedSurface.clusterComplex_iso_taggedArcComplex_proved
#print axioms MarkedSurface.clusterComplex_iso_taggedArcComplex_proved
