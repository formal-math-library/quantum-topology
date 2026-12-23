/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.MarkedSurface.LaurentPositivity.Statements
import Canon.MarkedSurface.LaurentPositivity.Proofs

example : type_of% @MarkedSurface.clusterVariables_subset_positiveLaurent := @MarkedSurface.clusterVariables_subset_positiveLaurent_proved
#print axioms MarkedSurface.clusterVariables_subset_positiveLaurent_proved
