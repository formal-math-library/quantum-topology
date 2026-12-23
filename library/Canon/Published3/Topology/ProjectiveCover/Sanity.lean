/-
Tests for the double covering of real projective space by the sphere.
-/
import Canon.Published3.Topology.ProjectiveCover
import Canon.Lemmas.Manifold.ProjectiveSpaceCover
import Canon.Lemmas.Topology.InvolutionCover

/-!
# Tests for the double covering of real projective space by the sphere

* The image of a point of the sphere is the line that it spans.
* The fibres are the pairs of opposite points.
* The map is a covering map, and a local diffeomorphism.
-/

namespace Published3

open Metric
open scoped Manifold ContDiff

variable {n : ℕ}

/-- The image of a point `x` of the sphere is the line that `x` spans. -/
theorem submodule_projectiveCover (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Projectivization.submodule (projectiveCover n x) =
      Submodule.span ℝ {(x : EuclideanSpace ℝ (Fin (n + 1)))} :=
  Projectivization.submodule_mk _ _

/-- Two points of the sphere have the same image exactly when they are equal or opposite. -/
theorem projectiveCover_eq_iff {x y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} :
    projectiveCover n x = projectiveCover n y ↔ x = y ∨ x = -y :=
  FinRealProjectiveSpace.proj_eq_proj_iff

/-- Every line through the origin meets the sphere. -/
theorem surjective_projectiveCover : Function.Surjective (projectiveCover n) := by
  intro p
  induction p using Projectivization.ind with
  | h v hv =>
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    refine ⟨⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨‖v‖⁻¹, rfl⟩

/-- Every fibre has exactly two points. -/
theorem ncard_projectiveCover_preimage (p : FinRealProjectiveSpace n) :
    (projectiveCover n ⁻¹' {p}).ncard = 2 := by
  obtain ⟨x, rfl⟩ := surjective_projectiveCover p
  have h : projectiveCover n ⁻¹' {projectiveCover n x} = {x, -x} := by
    ext y
    rw [Set.mem_preimage, Set.mem_singleton_iff, projectiveCover_eq_iff]
    rfl
  exact (congrArg Set.ncard h).trans (Set.ncard_pair (ne_neg_of_mem_unit_sphere ℝ x))

/-- The map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_projectiveCover :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (projectiveCover n) :=
  FinRealProjectiveSpace.isLocalDiffeomorph_proj

/-- The map is a covering map. -/
theorem isCoveringMap_projectiveCover : IsCoveringMap (projectiveCover n) :=
  isCoveringMap_of_involution (projectiveCover n).continuous
    surjective_projectiveCover continuous_neg neg_involutive
    (fun x => (ne_neg_of_mem_unit_sphere ℝ x).symm) fun a b => by rw [eq_comm, projectiveCover_eq_iff]

end Published3
