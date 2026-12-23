/-
Planar models of a surface.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PlanarSurface
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Planar models

A regular injective map of a connected oriented surface to the plane preserves the orientation
after a linear identification of the plane, and its image is the closure of its interior.

## Main results

* `TuraevViro.Surfaces.exists_positive_model`: the positive model.
* `TuraevViro.Surfaces.closure_interior_range`: the image is the closure of its interior.
-/

open Function Set Manifold
open scoped Topology Manifold ContDiff

noncomputable section

namespace TuraevViro.Surfaces

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) 1 X]

/-- A regular map of a connected oriented surface to the plane preserves the orientation after a
linear identification of the plane. -/
theorem exists_positive_model [PreconnectedSpace X] (o : Manifold.Orientation (𝓡∂ 2) X)
    {ι : X → ℂ} (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 ι)
    (hιd : ∀ x, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι x)) :
    ∃ (J : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ) (j : X → EuclideanSpace ℝ (Fin 2)),
      ContMDiff (𝓡∂ 2) (𝓡 2) 1 j ∧ o.Preserves (Orientation.euclidean 2) j ∧
        ∀ x, J (j x) = ι x := by
  let P : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ := planeToComplex.toContinuousLinearEquiv
  set j := P.symm ∘ ι
  have hP : ∀ z : ℂ, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) 1 P.symm z := fun z =>
    P.symm.contDiff.contMDiff z
  have hj : ContMDiff (𝓡∂ 2) (𝓡 2) 1 j := fun x => (hP _).comp x (hι x)
  have hjb : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) j x) := fun x => by
    rw [mfderiv_comp x ((hP _).mdifferentiableAt one_ne_zero) (hι.mdifferentiableAt one_ne_zero),
      mfderiv_eq_fderiv, P.symm.fderiv]
    exact P.symm.bijective.comp (hιd x)
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨P, j, hj, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  rcases Orientation.preservesAt_or_neg o (Orientation.euclidean 2) (hjb x₀) with h₀ | h₀
  · exact ⟨P, j, hj, fun x => h₀.of_isPreconnected isPreconnected_univ (fun y _ => hj y)
      (fun y _ => hjb y) (mem_univ x₀) (mem_univ x), fun x => P.apply_symm_apply _⟩
  let A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (P.trans Complex.conjCLE).trans P.symm
  have hA : (Orientation.euclidean 2).Reverses (Orientation.euclidean 2) A := by
    refine (Orientation.euclidean_reverses_continuousLinearEquiv_iff A).2 ?_
    have : (A.toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        (P.symm.toLinearEquiv : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
          Complex.conjAe.toLinearMap ∘ₗ
            (P.symm.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) :=
      LinearMap.ext fun x => by simp [A]
    rw [this, LinearMap.det_conj, Complex.det_conjAe]
    norm_num
  refine ⟨A.symm.trans P, A ∘ j, fun x => (A.contDiff.contMDiff _).comp x (hj x), fun x => ?_,
    fun x => ?_⟩
  rotate_left
  · show P (A.symm (A (j x))) = _
    rw [A.symm_apply_apply]
    exact P.apply_symm_apply _
  have h₁ := h₀.of_isPreconnected isPreconnected_univ (fun y _ => hj y) (fun y _ => hjb y)
    (mem_univ x₀) (mem_univ x)
  refine Orientation.PreservesAt.comp ?_ h₁ ((A.contDiff.contMDiff _).mdifferentiableAt one_ne_zero)
    ((hj x).mdifferentiableAt one_ne_zero)
  exact (hA (j x)).of_neg_right

/-- The inner points of a planar surface are those over the interior of the image. -/
theorem isInteriorPoint_iff_mem_interior_range' [CompactSpace X] {ι : X → ℂ} (hι : Continuous ι)
    (hιi : Injective ι) (x : X) : (𝓡∂ 2).IsInteriorPoint x ↔ ι x ∈ interior (range ι) := by
  let P : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := planeToComplex.symm.toHomeomorph
  rw [isInteriorPoint_iff_mem_interior_range (P.continuous.comp hι) (P.injective.comp hιi),
    range_comp, ← P.image_interior]
  exact P.injective.mem_set_image

/-- The inner points of a surface are dense. -/
theorem mem_closure_isInteriorPoint (x : X) :
    x ∈ closure {y : X | (𝓡∂ 2).IsInteriorPoint y} := by
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  obtain ⟨S, -, ⟨w, hw⟩, hST, hSN, -⟩ := exists_isPreconnected_planarChart (I := 𝓡∂ 2) x hN
  refine ⟨(planarChart (𝓡∂ 2) x).symm w, hSN w hw, ?_⟩
  exact ((mem_planarChart_source (I := 𝓡∂ 2)).1
    ((planarChart (𝓡∂ 2) x).map_target (hST hw))).2

/-- The image of a planar surface is the closure of its interior. -/
theorem closure_interior_range [CompactSpace X] {ι : X → ℂ} (hι : Continuous ι)
    (hιi : Injective ι) : closure (interior (range ι)) = range ι := by
  refine Subset.antisymm (closure_minimal interior_subset (isCompact_range hι).isClosed) ?_
  rintro _ ⟨x, rfl⟩
  refine map_mem_closure hι (mem_closure_isInteriorPoint x) fun y hy => ?_
  exact (isInteriorPoint_iff_mem_interior_range' hι hιi y).1 hy

end TuraevViro.Surfaces
