/-
Tests of the scalar curvature.
-/
import Canon.Lemmas.Published5.ScalarCurvature
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Lemmas.Riemannian.Global.LocalIsometry
import Canon.Lemmas.Riemannian.RoundSphere
import Canon.Lemmas.Riemannian.ScaleMetric
import Canon.Published5.RicciSurgery.ScalarCurvature
import Canon.Riemannian.Isometry

/-!
# Tests for `Published5.RicciSurgery.scalarCurvature`
-/

namespace Published5.RicciSurgery.scalarCurvature

open scoped Manifold ContDiff
open Bundle Riemannian

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The scalar curvature is that of the metric in coordinates. -/
theorem eq_scal (g : RiemannianMetric n M) (x : M) : scalarCurvature g x = Global.scal g x :=
  sum_inv_gram_mul_ricciTensor g x

/-- The scalar curvature is the sum of the Ricci curvatures in the directions of an orthonormal
basis of the tangent space. -/
theorem eq_sum_orthonormal (g : RiemannianMetric n M) (x : M) (b : Fin n → TangentSpace (𝓡 n) x)
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    scalarCurvature g x = ∑ i, ricciTensor g x (b i) (b i) := by
  have hm := isMetricOn_chartMetric g (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  let F : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    (LinearMap.lflip.comp (curvatureLM hm hy).flip).compr₂ (LinearMap.trace ℝ _)
  have hF (v w : EuclideanSpace ℝ (Fin n)) : F v w = ricciTensor g x v w :=
    (ricci_eq_trace hm hy v w).symm
  let G : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := bilinLM (g.inner x)
  let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (stdBasis n).constr ℝ b
  have hA (i : Fin n) : A (stdBasis n i) = b i := (stdBasis n).constr_basis ℝ b i
  have hGA (i j : Fin n) : G (A (stdBasis n i)) (A (stdBasis n j)) = if i = j then 1 else 0 := by
    rw [hA, hA]
    exact hb i j
  have h1 : LinearMap.toMatrix₂ (stdBasis n) (stdBasis n) (G.compl₁₂ A A) = 1 :=
    Matrix.ext fun i j => (LinearMap.toMatrix₂_apply _ _ _ i j).trans (hGA i j)
  have hinj : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun u hu => (stdBasis n).ext_elem fun i => ?_
    have hu' : (stdBasis n).coord i = (G.compl₁₂ A A).flip (stdBasis n i) :=
      (stdBasis n).ext fun j => by
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        exact (hGA j i).symm
    have h0 : (stdBasis n).coord i u = G (A u) (A (stdBasis n i)) := LinearMap.congr_fun hu' u
    rw [hu, map_zero, LinearMap.zero_apply] at h0
    rw [map_zero]
    exact h0
  have key := sum_inv_mul_pullback (G.compl₁₂ A A) G F hinj fun u v => rfl
  simp only [h1, inv_one, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at key
  refine Eq.trans ?_ (key.symm.trans (Finset.sum_congr rfl fun i _ =>
    (congrArg₂ (fun v w => F v w) (hA i) (hA i)).trans (hF _ _)))
  simp only [G, hF, stdBasis_apply]
  rfl

/-- A metric of constant sectional curvature `κ` has scalar curvature `n (n - 1) κ`. -/
theorem of_hasConstantCurvature {g : RiemannianMetric n M} {κ : ℝ} (h : HasConstantCurvature g κ)
    (x : M) : scalarCurvature g x = n * (n - 1) * κ :=
  (eq_scal g x).trans (scal_of_hasConstantCurvature h x)

/-- The unit sphere of dimension `n` has scalar curvature `n (n - 1)`. -/
theorem unitSphere (n : ℕ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    scalarCurvature (sphereRoundMetric n) x = n * (n - 1) :=
  (of_hasConstantCurvature (hasConstantCurvature_sphereRoundMetric n) x).trans (mul_one _)

/-- Multiplying the metric by `c` divides the scalar curvature by `c`. -/
theorem scaled (g : RiemannianMetric n M) {c : ℝ} (hc : 0 < c) (x : M) :
    scalarCurvature (scaleMetric g c) x = c⁻¹ * scalarCurvature g x := by
  rw [eq_scal, eq_scal, Global.scal_scaleMetric hc]

/-- The scalar curvature is a smooth function. -/
theorem smooth (g : RiemannianMetric n M) : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (scalarCurvature g) :=
  (funext (eq_scal g) : scalarCurvature g = _) ▸ Global.contMDiff_scal g

/-- Isometries preserve the scalar curvature. -/
theorem comp_isometry {g : RiemannianMetric n M} {h : RiemannianMetric n N}
    {f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N} (hf : IsIsometry g h f) (x : M) :
    scalarCurvature h (f x) = scalarCurvature g x := by
  rw [eq_scal, eq_scal]
  exact (Global.scal_comp_eq (Φ := f.toHomeomorph.toOpenPartialHomeomorph) f.contMDiff.contMDiffOn
    (fun x _ => hf x) (Set.mem_univ x)).symm

end Published5.RicciSurgery.scalarCurvature
