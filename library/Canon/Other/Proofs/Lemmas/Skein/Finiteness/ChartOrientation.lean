import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Skein.SkeinModule

/-!
# Orientations of space coordinates

A positive embedding of space preserves orientations, and so does the map putting the plane and
the line together to space when it stretches the line positively.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The differential of a positive embedding of space carries the standard orientation to the
orientation of the manifold. -/
theorem IsPositiveEmbedding.preservesOrientation_differential {o : ManifoldOrientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsPositiveEmbedding o φ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    PreservesOrientation (differential (𝓡 3) I φ p).toLinearMap (euclideanOrientation 3)
      (o.orient (φ p)) := by
  obtain ⟨-, -, h, hpos⟩ := hφ
  have h' : finrank ℝ E = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [h, finrank_euclideanSpace_fin]
  obtain ⟨g, hg, hgo, hgv⟩ := hpos p
  rw [← hgo, euclideanOrientation, Basis.orientation,
    preservesOrientation_rayOfNeZero_iff _ _ h'
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm)), Basis.det_self, one_mul]
  convert hgv using 2
  funext i
  simp [frameMap]

/-- A plane and a positively stretched line give space with its standard orientation. -/
theorem preservesOrientation_plane_line {c : ℝ} (hc : 0 < c)
    (A : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hA : ∀ p t, A (p, t) = !₂[p 0, p 1, c * t]) :
    PreservesOrientation A (prodOrientation (euclideanOrientation 2) realOrientation)
      (euclideanOrientation 3) := by
  have h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) := by simp
  set b₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm) with hb₂
  set b₁ := (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm) with hb₁
  rw [euclideanOrientation, euclideanOrientation, realOrientation, Basis.orientation,
    Basis.orientation, Basis.orientation, prodOrientation_rayOfNeZero,
    preservesOrientation_rayOfNeZero_iff _ _ h
      ((b₂.prod b₁).reindex (prodFrameEquiv (EuclideanSpace ℝ (Fin 2)) ℝ))]
  have hb : (⇑((b₂.prod b₁).reindex (prodFrameEquiv (EuclideanSpace ℝ (Fin 2)) ℝ))) =
      prodFrame b₂ b₁ := by
    funext i
    rw [prodFrame, Function.comp_apply, Basis.reindex_apply]
    rcases (prodFrameEquiv (EuclideanSpace ℝ (Fin 2)) ℝ).symm i with j | j <;> simp
  rw [hb, prodForm_apply, Basis.det_self, Basis.det_self, one_mul, one_mul, Basis.det_reindex,
    Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, frameMap, prodFrame, prodFrameEquiv, hA, hb₂, hb₁,
    finSumFinEquiv, Fin.addCases, finCongr]
  exact hc

end Canon.Skein
