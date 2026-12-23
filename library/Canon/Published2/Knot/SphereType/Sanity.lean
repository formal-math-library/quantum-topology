import Canon.Knot.Standard
import Canon.Lemmas.Knot.ParametrizedBridge
import Canon.Lemmas.Knot.TrefoilChiral
import Canon.Published2.Knot.SphereType

/-!
# Tests for the types of knots in the 3-sphere

The type of the image of a knot of space is its type, so that the choice in the definition is
harmless; knots in the sphere have the same type exactly when they are isotopic; all knot types
occur; and the two trefoils have different types.
-/

namespace Published2.Knot.SphereTypeSanity

open scoped Manifold

variable {K K' : _root_.Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The type does not depend on the choice of the knot of space. -/
theorem sphereKnotType_eq {L : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB L.toSphere) : sphereKnotType K = L.knotType :=
  _root_.Knot.Link.knotType_eq_iff.2 (_root_.Knot.Link.isotopic_of_isotopic_toSphere_both
    (_root_.Knot.Link.exists_isotopic_toSphere K).choose_spec h)

/-- The type of the image of a knot of space. -/
theorem sphereKnotType_toSphere (L : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    sphereKnotType L.toSphere = L.knotType :=
  sphereKnotType_eq (_root_.Knot.Link.IsotopicB.refl _)

/-- Two knots in the sphere have the same type exactly when they are isotopic. -/
theorem sphereKnotType_eq_iff : sphereKnotType K = sphereKnotType K' ↔ K.IsotopicB K' := by
  obtain ⟨L, hL⟩ := _root_.Knot.Link.exists_isotopic_toSphere K
  obtain ⟨L', hL'⟩ := _root_.Knot.Link.exists_isotopic_toSphere K'
  rw [sphereKnotType_eq hL, sphereKnotType_eq hL', _root_.Knot.Link.knotType_eq_iff,
    ← _root_.Knot.Link.isotopic_toSphere_iff]
  exact ⟨fun e => hL.trans (e.trans hL'.symm), fun e => hL.symm.trans (e.trans hL')⟩

/-- Every knot type is the type of a knot in the sphere. -/
theorem sphereKnotType_surjective : Function.Surjective sphereKnotType := fun κ => by
  obtain ⟨L, rfl⟩ := _root_.Knot.Link.knotType_surjective κ
  exact ⟨L.toSphere, sphereKnotType_toSphere L⟩

/-- Example. The left trefoil. -/
theorem sphereKnotType_leftTrefoil :
    sphereKnotType _root_.Knot.leftTrefoil.toSphere = _root_.Knot.leftTrefoil.knotType :=
  sphereKnotType_toSphere _

/-- Non-example. The two trefoils have different types in the sphere. -/
theorem sphereKnotType_leftTrefoil_ne_rightTrefoil :
    sphereKnotType _root_.Knot.leftTrefoil.toSphere ≠
      sphereKnotType _root_.Knot.rightTrefoil.toSphere := by
  rw [sphereKnotType_toSphere, sphereKnotType_toSphere, Ne, _root_.Knot.Link.knotType_eq_iff]
  exact _root_.Knot.not_isotopic_leftTrefoil_rightTrefoil

end Published2.Knot.SphereTypeSanity
