/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.EssentialTorus.Statements
import Canon.Manifold3.EssentialTorus.Proofs

example : type_of% @Knot.exists_isEssentialTorus_iff_isSatellite := @Knot.exists_isEssentialTorus_iff_isSatellite_proved
#print axioms Knot.exists_isEssentialTorus_iff_isSatellite_proved
