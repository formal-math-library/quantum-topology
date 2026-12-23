import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepStrand
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding

/-!
# Scaled cubes

A scaling of the coordinates by positive factors followed by a translation keeps positive
embeddings positive and takes the cube to a box.

## Main statements

* `Canon.Skein.IsPositiveEmbedding.comp_axisAffine`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M} {a : Fin 3 → ℝ}

/-- The determinant of a scaling is the product of its factors. -/
lemma det_axisScale (a : Fin 3 → ℝ) :
    LinearMap.det ((axisScale a : Space →L[ℝ] Space) : Space →ₗ[ℝ] Space) = ∏ i, a i := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    show LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      ((axisScale a : Space →L[ℝ] Space) : Space →ₗ[ℝ] Space) = Matrix.diagonal a from ?_,
    Matrix.det_diagonal]
  ext i j
  rw [LinearMap.toMatrix_apply]
  by_cases h : i = j <;> simp [h]

/-- A positive embedding after a scaling by positive factors and a translation is positive. -/
theorem IsPositiveEmbedding.comp_axisAffine {φ : Space → M} (hφ : IsPositiveEmbedding o φ)
    (ha : ∀ i, 0 < a i) (b : Space) : IsPositiveEmbedding o (φ ∘ axisAffine a b) := by
  have hd : ∀ p, HasFDerivAt (axisAffine a b) (axisScale a) p := fun p =>
    (axisScale a).hasFDerivAt.add_const b
  have hsm : ContDiff ℝ ∞ (axisAffine a b) := (axisScale a).contDiff.add contDiff_const
  have hinj : Injective (axisAffine a b) := fun p q h => by
    ext i
    have := congrArg (fun z : Space => z i) h
    simpa [axisAffine, (ha i).ne'] using this
  refine isPositiveEmbedding_of_isOrientationPreserving (hφ.2.1.comp hsm.contMDiff)
    (hφ.1.injective.comp hinj) (hφ.isOrientationPreserving.comp (g := φ) (f := axisAffine a b)
      (fun p => ?_) (hφ.2.1.mdifferentiable (by simp))
      (hsm.contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)))
  show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
  rw [preservesOrientation_self_iff_det_pos, Skein.Closure.differential_eq_fderiv, (hd p).fderiv]
  exact (det_axisScale a).symm ▸ Finset.prod_pos fun i _ => ha i

/-- The scaled and translated closed cube. -/
theorem image_axisAffine_closedBox (ha : ∀ i, 0 < a i) (b : Space) :
    axisAffine a b '' closedBox = {p | ∀ i, |p i - b i| ≤ a i} := by
  ext p
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨z, hz, rfl⟩ i
    simpa [axisAffine, abs_mul, abs_of_pos (ha i)] using mul_le_mul_of_nonneg_left (hz i) (ha i).le
  · refine ⟨WithLp.toLp 2 fun i => (p i - b i) / a i, fun i => ?_, ?_⟩
    · simpa [abs_div, abs_of_pos (ha i), div_le_one (ha i)] using h i
    · ext i
      simp [axisAffine, mul_div_cancel₀ _ (ha i).ne']

end Canon.Skein

end
