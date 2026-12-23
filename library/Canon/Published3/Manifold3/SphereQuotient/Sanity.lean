/-
Tests for the quotients of the 3-sphere by groups of unit quaternions.
-/
import Canon.Published3.Manifold3.SphereQuotient
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold3.ProjectiveCover

/-!
# Tests for `Published3.sphereQuotientMap` and `Published3.sphereQuotientOrientation`
-/

namespace Published3

namespace SphereQuotientSanity

open Metric
open scoped Quaternion Manifold ContDiff

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four

/-- The projection is onto. -/
theorem sphereQuotientMap_surjective (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) :
    Function.Surjective (sphereQuotientMap G) :=
  (Manifold3.SphereQuotient.mk_surjective G).comp Quaternion.unitSphereHomeomorph.symm.surjective

/-- Two points of the sphere have the same image if and only if the quaternion of the second is
that of the first multiplied on the left by an element of the group. -/
theorem sphereQuotientMap_eq_iff (G : Subgroup (sphere (0 : ℍ[ℝ]) 1))
    (x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereQuotientMap G x = sphereQuotientMap G y ↔
      ∃ g ∈ G, Quaternion.linearIsometryEquivTuple.symm y.1 =
        g.1 * Quaternion.linearIsometryEquivTuple.symm x.1 :=
  (Manifold3.SphereQuotient.mk_eq_mk_iff G).trans
    (exists_congr fun _ => and_congr_right fun _ => Subtype.ext_iff)

/-- For a finite group the projection is a covering map. -/
theorem sphereQuotientMap_isCoveringMap (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) [Finite G] :
    IsCoveringMap (sphereQuotientMap G) :=
  (Manifold3.SphereQuotient.isCoveringMap_mk G).comp_homeomorph
    Quaternion.unitSphereHomeomorph.symm

/-- For a finite group the projection is a local diffeomorphism. -/
theorem sphereQuotientMap_isLocalDiffeomorph (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) [Finite G] :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ω (sphereQuotientMap G) := fun x =>
  (Diffeomorph.isLocalDiffeomorph
      { toEquiv := Quaternion.unitSphereHomeomorph.symm.toEquiv
        contMDiff_toFun := Quaternion.contMDiff_unitSphereHomeomorph_symm
        contMDiff_invFun := Quaternion.contMDiff_unitSphereHomeomorph } x).comp (𝓡 3) _
    (Manifold3.SphereQuotient.isLocalDiffeomorph_mk G _)

/-- Every point of the quotient has as many points above it as the group has elements. -/
theorem sphereQuotientMap_card_fibre (G : Subgroup (sphere (0 : ℍ[ℝ]) 1))
    (P : Manifold3.SphereQuotient G) : Nat.card (sphereQuotientMap G ⁻¹' {P}) = Nat.card G :=
  (Nat.card_congr
    (Quaternion.unitSphereHomeomorph.symm.toEquiv.subtypeEquiv fun _ => Iff.rfl)).trans
    (Manifold3.SphereQuotient.card_fiber_mk G P)

/-- For the trivial group the projection is a homeomorphism: the quotient is the sphere. -/
theorem sphereQuotientMap_bot : IsHomeomorph (sphereQuotientMap ⊥) :=
  (Manifold3.SphereQuotient.isHomeomorph_mk_of_subsingleton ⊥).comp
    Quaternion.unitSphereHomeomorph.symm.isHomeomorph

/-- For the group `{1, -1}` the quotient is real projective three-space: exactly the opposite points
are identified. -/
theorem sphereQuotientMap_signSubgroup (x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereQuotientMap Quaternion.signSubgroup x = sphereQuotientMap Quaternion.signSubgroup y ↔
      y = x ∨ y = -x :=
  Manifold3.projectiveCover_eq_iff

/-- The projection of the 3-sphere preserves orientation, the sphere being oriented as the boundary
of the unit ball. -/
theorem sphereQuotientOrientation_preserves (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) [Finite G] :
    (Manifold.sphereOrientation 3).Preserves (sphereQuotientOrientation G)
      (sphereQuotientMap G) := fun x => by
  obtain ⟨y, rfl⟩ := Quaternion.unitSphereHomeomorph.surjective x
  refine Manifold.Orientation.PreservesAt.of_comp_right (o := Quaternion.sphereOrientation)
    (Manifold.Orientation.preserves_comap _ _ _ _ y) ?_
    ((sphereQuotientMap_isLocalDiffeomorph G).contMDiff.mdifferentiableAt (by simp))
    ((Quaternion.contMDiff_unitSphereHomeomorph y).mdifferentiableAt (by simp))
  have h : sphereQuotientMap G ∘ Quaternion.unitSphereHomeomorph =
      Manifold3.SphereQuotient.mk G :=
    funext fun z => congrArg (Manifold3.SphereQuotient.mk G)
      (Quaternion.unitSphereHomeomorph.symm_apply_apply z)
  rw [h]
  exact (Manifold3.SphereQuotient.existsUnique_preserves_mk G
    Quaternion.sphereOrientation).choose_spec.1 y

/-- The inverse stereographic projection `ℝ³ → S³` followed by the projection onto the quotient is a
positive chart of the quotient. -/
theorem sphereQuotientOrientation_stereoInv (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) [Finite G] :
    (Manifold.Orientation.euclidean 3).Preserves (sphereQuotientOrientation G)
      (sphereQuotientMap G ∘ Knot.stereoInv) := fun x =>
  (sphereQuotientOrientation_preserves G _).comp (Knot.preserves_stereoInv x)
    ((sphereQuotientMap_isLocalDiffeomorph G).contMDiff.mdifferentiableAt (by simp))
    (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))

/-- No other orientation of the quotient makes the projection of the 3-sphere preserve
orientation. -/
theorem sphereQuotientOrientation_unique (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) [Finite G]
    (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient G))
    (h : (Manifold.sphereOrientation 3).Preserves o (sphereQuotientMap G)) :
    o = sphereQuotientOrientation G :=
  h.eq_of_surjective (sphereQuotientOrientation_preserves G) (sphereQuotientMap_surjective G)

end SphereQuotientSanity

end Published3
