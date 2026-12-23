/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.NormalSurface.Gluing.Statements
import Canon.NormalSurface.Gluing.Proofs.Criterion

example : type_of% @TetrahedralGluing.homeomorph_sphere_iff_exists_almostNormal_sphere := @TetrahedralGluing.homeomorph_sphere_iff_exists_almostNormal_sphere_proved
#print axioms TetrahedralGluing.homeomorph_sphere_iff_exists_almostNormal_sphere_proved
