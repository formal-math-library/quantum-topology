/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.NormalSurface.Gluing.Statements
import Canon.NormalSurface.Gluing.Proofs

example : type_of% @TetrahedralGluing.exists_weight_bound_almostNormal_sphere := @TetrahedralGluing.exists_weight_bound_almostNormal_sphere_proved
#print axioms TetrahedralGluing.exists_weight_bound_almostNormal_sphere_proved
