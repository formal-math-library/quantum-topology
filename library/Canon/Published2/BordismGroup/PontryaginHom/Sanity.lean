import Canon.Published2.Bordism.PontryaginNumber.Sanity
import Canon.Published2.BordismGroup.PontryaginHom

/-!
# Tests of the first Pontryagin number on the bordism group

The homomorphism sends the class of a manifold to its first Pontryagin number. So the class of the
complex projective plane has infinite order.
-/

namespace Published2.BordismGroup.PontryaginHomSanity

open BordismB

/-- The value on the class of a manifold. -/
theorem pontryaginHom_mk (M : ClosedOrientedManifold 4) :
    pontryaginHom (BordismB.BordismGroup.mk M) = Bordism.pontryaginNumber M :=
  BordismB.BordismGroup.lift_mk _ _ _ M

/-- The class of the complex projective plane has infinite order. -/
theorem zsmul_projectivePlane_ne_zero {n : ℤ} (hn : n ≠ 0) : n • BordismB.BordismGroup.mk
    { carrier := Kirby.ProjectivePlane, orientation := Kirby.ProjectivePlane.orientation } ≠ 0 := by
  intro h
  have h1 := congrArg pontryaginHom h
  rw [map_zsmul, pontryaginHom_mk, Bordism.PontryaginNumberSanity.pontryaginNumber_projectivePlane,
    map_zero, zsmul_eq_mul] at h1
  exact hn (by simpa using h1)

end Published2.BordismGroup.PontryaginHomSanity
