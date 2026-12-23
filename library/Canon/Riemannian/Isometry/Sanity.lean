import Canon.Geometry.Manifold.Classical.Basic
import Canon.Riemannian.Isometry
import Canon.Riemannian.Witnesses
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Tests for isometries of Riemannian manifolds

The identity, compositions and inverses of isometries are isometries; linear isometries and
translations of Euclidean space are isometries and a dilation is not. The notion agrees with
`Manifold.IsRiemannianIsometry`.
-/

namespace Riemannian.IsometrySanity

open scoped Manifold ContDiff
open Bundle

variable {n : ℕ} {M N P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  [IsManifold (𝓡 n) ∞ P]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)}
  {k : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : P => TangentSpace (𝓡 n) x)}

/-- The identity is an isometry. -/
theorem refl : IsIsometry g g (Diffeomorph.refl (𝓡 n) M ∞) := by
  intro x v w
  simp [Diffeomorph.coe_refl, mfderiv_id]
  rfl

/-- The composite of two isometries is an isometry. -/
theorem trans {f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N} {f' : N ≃ₘ⟮𝓡 n, 𝓡 n⟯ P} (hf : IsIsometry g h f)
    (hf' : IsIsometry h k f') : IsIsometry g k (f.trans f') := by
  intro x v w
  rw [Diffeomorph.coe_trans, mfderiv_comp x (f'.mdifferentiable (by simp) _)
    (f.mdifferentiable (by simp) x)]
  exact (hf' (f x) _ _).trans (hf x v w)

/-- The notion is that of `Manifold.IsRiemannianIsometry` for the inner products of the two
metrics. -/
theorem iff_isRiemannianIsometry (f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) :
    IsIsometry g h f ↔
      letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
      Manifold.IsRiemannianIsometry (𝓡 n) (𝓡 n) f.toEquiv :=
  letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  ⟨fun hf => ⟨f.contMDiff, f.symm.contMDiff, hf⟩, fun hf => hf.inner_mfderiv⟩

/-- A linear isometry of Euclidean space is an isometry of the flat metric. -/
theorem linearIsometry (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsIsometry (flatMetric _) (flatMetric _) L.toContinuousLinearEquiv.toDiffeomorph := by
  intro x v w
  rw [ContinuousLinearEquiv.coe_toDiffeomorph, mfderiv_eq_fderiv,
    ContinuousLinearEquiv.fderiv]
  exact L.inner_map_map v w

/-- The dilation by two of the line is not an isometry of the flat metric. -/
theorem not_dilation :
    ¬ IsIsometry (flatMetric _) (flatMetric _)
      (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin 1))
        (Units.mk0 (2 : ℝ) two_ne_zero)).toDiffeomorph := by
  intro hf
  have := hf 0 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  rw [ContinuousLinearEquiv.coe_toDiffeomorph, mfderiv_eq_fderiv,
    ContinuousLinearEquiv.fderiv] at this
  change inner ℝ ((2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    ((2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      inner ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) at this
  simp [norm_smul] at this
  norm_num at this

end Riemannian.IsometrySanity
