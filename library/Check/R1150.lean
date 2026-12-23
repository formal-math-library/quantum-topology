/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KnotsQuivers.Statements
import Canon.KnotsQuivers.Proofs.RationalLink

example : type_of% @KnotsQuivers.exists_quiver_rationalLink := @KnotsQuivers.exists_quiver_rationalLink_proved
#print axioms KnotsQuivers.exists_quiver_rationalLink_proved
