/-
Tests for the projection of the unit quaternions onto a spherical space form.
-/
import Canon.Published3.Manifold3.SphereQuotient
import Canon.Published3.Manifold3.SphericalProjection
import Canon.Lemmas.Links3.Manifold3.SphericalProjection
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Separation.Connected

/-!
# Tests for the projection onto a spherical space form

* The orbit projection of a finite group of unit quaternions, and the identity for the trivial
  group.
* A group with a projection is finite; the group of all unit quaternions has none.
* The projection is a covering map, and its fibres have as many points as the group.
-/

namespace Published3

namespace SphericalSpaceForm

open Manifold3
open scoped Manifold ContDiff Quaternion

attribute [local instance] Manifold.finrank_real_quaternion_fact

/-- The orbit projection of a finite group of unit quaternions is an example. -/
theorem isProjection_mk (G : Subgroup (Metric.sphere (0 : ℍ[ℝ]) 1)) [Finite G] :
    IsProjection G (SphereQuotient.mk G) :=
  .mk_orbit G

/-- The projection `Published3.sphereQuotientMap` of the 3-sphere onto the orbit space of a finite
group is an example, when the unit quaternions are read as points of the 3-sphere. -/
theorem isProjection_sphereQuotientMap (G : Subgroup (Metric.sphere (0 : ℍ[ℝ]) 1)) [Finite G] :
    IsProjection G (sphereQuotientMap G ∘ Quaternion.unitSphereHomeomorph) := by
  have h : sphereQuotientMap G ∘ Quaternion.unitSphereHomeomorph = SphereQuotient.mk G :=
    funext fun x => congrArg (SphereQuotient.mk G)
      (Quaternion.unitSphereHomeomorph.symm_apply_apply x)
  rw [h]
  exact isProjection_mk G

/-- The identity of the sphere is the projection for the trivial group. -/
theorem isProjection_id :
    IsProjection ⊥ (id : Metric.sphere (0 : ℍ[ℝ]) 1 → Metric.sphere (0 : ℍ[ℝ]) 1) :=
  .refl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {G : Subgroup (Metric.sphere (0 : ℍ[ℝ]) 1)} {π : Metric.sphere (0 : ℍ[ℝ]) 1 → M}

/-- A subgroup of the unit quaternions with a projection is finite. -/
theorem IsProjection.finite (h : IsProjection G π) : Finite G := by
  obtain ⟨U, hU, h1, hinj⟩ := h.isLocalDiffeomorph.isLocalHomeomorph.isLocallyInjective 1
  have hG : IsOpen ({1} : Set G) := by
    have hpre : ({1} : Set G) = Subtype.val ⁻¹' U := by
      ext g
      refine ⟨fun hg => ?_, fun hg => Subtype.ext (hinj hg h1 ?_)⟩
      · rw [Set.mem_singleton_iff.1 hg]
        exact h1
      · exact ((h.eq_iff _ _).2 ⟨g, g.2, (mul_one _).symm⟩).symm
    rw [hpre]
    exact hU.preimage continuous_subtype_val
  have : DiscreteTopology G := discreteTopology_of_isOpen_singleton_one hG
  have : CompactSpace G := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_discrete).isCompact
  exact finite_of_compact_of_discrete

/-- The group of all unit quaternions, whose orbit space is a point, has no projection. -/
theorem not_isProjection_top : ¬ IsProjection ⊤ π := by
  intro h
  have hfin := h.finite
  have : Finite (Metric.sphere (0 : ℍ[ℝ]) 1) :=
    Finite.of_injective (fun x => (⟨x, trivial⟩ : (⊤ : Subgroup (Metric.sphere (0 : ℍ[ℝ]) 1))))
      fun x y hxy => congrArg Subtype.val hxy
  have := Quaternion.connectedSpace_sphere
  have := PreconnectedSpace.trivial_of_discrete (X := Metric.sphere (0 : ℍ[ℝ]) 1)
  exact Quaternion.neg_one_ne_one_sphere (Subsingleton.elim _ _)

/-- The projection is a covering map, and the group acts on it by deck transformations. -/
theorem IsProjection.isQuotientCoveringMap (h : IsProjection G π) : IsQuotientCoveringMap π G := by
  have := h.finite
  have hπ := h.isLocalDiffeomorph.isLocalHomeomorph
  refine (hπ.isOpenMap.isQuotientMap hπ.continuous h.surjective).isQuotientCoveringMap_of_subgroup G
    ⟨inferInstance⟩ fun {x y} => (h.eq_iff x y).trans
      ⟨fun ⟨g, hg, he⟩ => ?_, fun hg => ⟨_, hg, (inv_mul_cancel_right y x).symm⟩⟩
  rwa [he, mul_inv_cancel_right]

/-- Every fibre of the projection has as many points as the group. -/
theorem IsProjection.ncard_preimage (h : IsProjection G π) (p : M) :
    (π ⁻¹' {p}).ncard = Nat.card G := by
  obtain ⟨x, rfl⟩ := h.surjective p
  have hx : π ⁻¹' {π x} = (· * x) '' (G : Set (Metric.sphere (0 : ℍ[ℝ]) 1)) := by
    ext y
    rw [Set.mem_preimage, Set.mem_singleton_iff, eq_comm, h.eq_iff]
    exact ⟨fun ⟨g, hg, he⟩ => ⟨g, hg, he.symm⟩, fun ⟨g, hg, he⟩ => ⟨g, hg, he.symm⟩⟩
  rw [hx, Set.ncard_image_of_injective _ (mul_left_injective x)]
  rfl

end SphericalSpaceForm

end Published3
