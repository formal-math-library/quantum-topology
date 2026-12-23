/-
Tests for the norm of the Ricci tensor.
-/
import Canon.Lemmas.Links3.Riemannian.ConstantScalarCurvature
import Canon.Lemmas.Links3.Riemannian.TensorInner
import Canon.Lemmas.Riemannian.Elliptisation.PlaneRicci
import Canon.Lemmas.Riemannian.RoundSphere
import Canon.Published3.Riemannian.RicciNorm

/-!
# Tests for the norm of the Ricci tensor

* It is the sum of the squares of the components in every orthonormal basis of the tangent space,
  so it depends on no chart; it is zero exactly where the Ricci tensor is.
* In constant curvature `κ` it is `n (n - 1)² κ²`, and on the round three-sphere it is `12`.
-/

namespace Published3.Riemannian.RicciNormSanity

open scoped Manifold ContDiff
open Bundle
open _root_.Riemannian (HasConstantCurvature IsMetricOn ricci ricciTensor)

variable {n : ℕ}

/-- The sum of the squares of the components in an orthonormal basis, in coordinates. -/
theorem tensorNormSq_ricciComponents
    {m : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} (hm : IsMetricOn m U)
    (hy : y ∈ U) {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : ∀ i j, m y (b i) (b j) = if i = j then 1 else 0) :
    tensorNormSq m (ricciComponents m) y = ∑ i, ∑ j, ricci m y (b i) (b j) ^ 2 := by
  set R := _root_.Riemannian.Plane.ricciLM hm hy
  have hR : ∀ v w, ricci m y v w = R v w :=
    fun v w => (_root_.Riemannian.Plane.ricciLM_apply hm hy v w).symm
  have hs (w : EuclideanSpace ℝ (Fin n)) : ∑ i, w i • EuclideanSpace.single i (1 : ℝ) = w := by
    ext k
    simp [Pi.single_apply]
  have hform (v : Fin 2 → EuclideanSpace ℝ (Fin n)) :
      (ricciComponents m).toForm y v = R (v 0) (v 1) := by
    rw [CovariantTensor.toForm_apply, Fintype.sum_equiv (finTwoArrowEquiv (Fin n)) _
      (fun I => R (EuclideanSpace.single I.1 (1 : ℝ)) (EuclideanSpace.single I.2 (1 : ℝ)) *
        (v 0 I.1 * v 1 I.2))
      (fun I => by rw [Fin.prod_univ_two, ← hR]; rfl), Fintype.sum_prod_type]
    conv_rhs => rw [← hs (v 0), ← hs (v 1)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [tensorNormSq, CovariantTensor.tensorInner_eq_sum hb]
  simp only [hform, hR, ← sq]
  exact (Fintype.sum_equiv (finTwoArrowEquiv (Fin n)) _ (fun K => R (b K.1) (b K.2) ^ 2)
    fun K => rfl).trans (Fintype.sum_prod_type _)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The sum of the squares of the components in an orthonormal basis of the tangent space. -/
theorem ricciNormSqAt_eq_sum (x : M) {b : Fin n → TangentSpace (𝓡 n) x}
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    ricciNormSqAt g x = ∑ i, ∑ j, ricciTensor g x (b i) (b j) ^ 2 :=
  tensorNormSq_ricciComponents (_root_.Riemannian.isMetricOn_chartMetric g (chart_mem_atlas _ x))
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)) fun i j => by
    rw [_root_.Riemannian.LocalModels.chartMetric_chartAt g.inner x]
    exact hb i j

/-- There is an orthonormal basis of the tangent space. -/
private theorem exists_orthonormal (x : M) : ∃ b : Fin n → TangentSpace (𝓡 n) x,
    ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := g.inner x
  obtain ⟨b, hb⟩ := CovariantTensor.exists_orthonormal (g := fun _ => B) (y := 0)
    (fun u v => g.symm x u v) fun u hu => g.pos x u hu
  exact ⟨b, hb⟩

/-- It is never negative. -/
theorem ricciNormSqAt_nonneg (x : M) : 0 ≤ ricciNormSqAt g x := by
  obtain ⟨b, hb⟩ := exists_orthonormal g x
  rw [ricciNormSqAt_eq_sum g x hb]
  positivity

/-- In constant curvature `κ` it is `n (n - 1)² κ²`. -/
theorem ricciNormSqAt_of_constant {κ : ℝ} (h : HasConstantCurvature g κ) (x : M) :
    ricciNormSqAt g x = n * ((n - 1) * κ) ^ 2 := by
  obtain ⟨b, hb⟩ := exists_orthonormal g x
  rw [ricciNormSqAt_eq_sum g x hb]
  simp [h.ricciTensor_eq, hb]

/-- On the round three-sphere it is twelve. -/
theorem ricciNormSqAt_sphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ricciNormSqAt (_root_.Riemannian.sphereRoundMetric 3) x = 12 := by
  rw [ricciNormSqAt_of_constant _ (_root_.Riemannian.hasConstantCurvature_sphereRoundMetric 3)]
  norm_num

/-- It is zero exactly where the Ricci tensor is. -/
theorem ricciNormSqAt_eq_zero_iff (x : M) :
    ricciNormSqAt g x = 0 ↔ ∀ v w, ricciTensor g x v w = 0 := by
  have hm := _root_.Riemannian.isMetricOn_chartMetric g (chart_mem_atlas _ x)
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  refine (CovariantTensor.tensorNormSq_eq_zero_iff (hm.symm _) (hm.pos _ hy) _).trans
    ⟨fun h v w => ?_, fun h I => h _ _⟩
  have hR : _root_.Riemannian.Plane.ricciLM hm hy = 0 :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun i =>
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun j => by
        simpa [_root_.Riemannian.Plane.ricciLM_apply, ricciComponents] using h ![i, j]
  exact (_root_.Riemannian.Plane.ricciLM_apply hm hy v w).symm.trans (by rw [hR]; rfl)

end Published3.Riemannian.RicciNormSanity
