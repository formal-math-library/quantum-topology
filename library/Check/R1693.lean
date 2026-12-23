/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Sutured.Floer.Statements
import Canon.Sutured.Floer.Proofs.SurfaceDecomposition

example : type_of% @Sutured.isSFH_surfaceDecomposition := @Sutured.isSFH_surfaceDecomposition_proved
#print axioms Sutured.isSFH_surfaceDecomposition_proved
