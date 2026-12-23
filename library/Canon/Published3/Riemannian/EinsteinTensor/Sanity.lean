import Canon.Lemmas.Links3.Riemannian.RoundSphere
import Canon.Lemmas.Riemannian.Geometrisation.EinsteinThree
import Canon.Published3.Riemannian.EinsteinTensor
import Canon.Published3.Riemannian.ScalarCurvature.Sanity

/-!
# Tests for the Einstein tensor

* In dimension three the value on a unit vector is minus the sectional curvature of the orthogonal
  plane.
* On a surface the tensor vanishes.
* The unit sphere of dimension `n` has the Einstein tensor `-(n - 1) (n - 2) / 2 g`.
-/

namespace Published3.Riemannian.EinsteinTensorSanity

open Module
open _root_.Riemannian (IsMetricOn centralMetric ricci sectionalCurvature)

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}

/-- The scalar curvature in an orthonormal basis. -/
theorem scalarCurvature_eq_sum_basis (hg : IsMetricOn g U) (hy : y ∈ U)
    (b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hb : ∀ i j, g y (b i) (b j) = if i = j then 1 else 0) :
    scalarCurvature g y = ∑ i, ricci g y (b i) (b i) := by
  obtain ⟨L, hL⟩ := ScalarCurvatureSanity.exists_linearMap hg hy
  have hL' : ∀ v w, g y (L v) w = ricci g y v w := fun v w => by
    rw [hL, ScalarCurvatureSanity.metric_ricciEndomorphism hg hy]
  rw [ScalarCurvatureSanity.scalarCurvature_eq_trace hg hy L hL', LinearMap.trace_eq_matrix_trace ℝ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : g y (L (b i)) (b i) = ∑ k, b.repr (L (b i)) k * g y (b k) (b i) := by
    conv_lhs => rw [← b.sum_repr (L (b i)), map_sum, sum_apply]
    simp only [map_smul, smul_apply, smul_eq_mul]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← hL', h]
  simp [hb]

/-- In dimension three the value on a unit vector is minus the sectional curvature of the plane that
is orthogonal to the vector. -/
theorem einsteinTensor_three {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} {y : EuclideanSpace ℝ (Fin 3)}
    (hg : IsMetricOn g U) (hy : y ∈ U) (b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hb : ∀ i j, g y (b i) (b j) = if i = j then 1 else 0) :
    einsteinTensor g y (b 0) (b 0) = -sectionalCurvature g y (b 1) (b 2) := by
  have hR : ∀ i, ricci g y (b i) (b i) =
      ∑ k, g y (_root_.Riemannian.curvature g y (b k) (b i) (b i)) (b k) := fun i => by
    rw [hg.ricci_eq_sum hy b fun i j h => by rw [hb, if_neg h]]
    simp [hb]
  have hself : ∀ a c d, g y (_root_.Riemannian.curvature g y a a c) d = 0 := fun a c d => by
    simp [hg.curvature_eq hy]
  have hanti : ∀ a c d, _root_.Riemannian.curvature g y a c d =
      -_root_.Riemannian.curvature g y c a d := fun a c d => by
    simp only [hg.curvature_eq hy]
    abel
  have h34 := hg.apply_curvature_swap hy
  have hsym : ∀ i k, g y (_root_.Riemannian.curvature g y (b k) (b i) (b i)) (b k) =
      g y (_root_.Riemannian.curvature g y (b i) (b k) (b k)) (b i) := fun i k => by
    rw [hanti, map_neg, neg_apply, h34]
    simp
  rw [einsteinTensor, scalarCurvature_eq_sum_basis hg hy b hb, sectionalCurvature]
  simp only [hR, Fin.sum_univ_three, hself, hb]
  rw [hsym 0 1, hsym 0 2, hsym 1 2, h34 (b 1) (b 2) (b 1) (b 2)]
  simp
  ring

/-- The Einstein tensor of a surface vanishes. -/
theorem einsteinTensor_surface {g : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {y : EuclideanSpace ℝ (Fin 2)}
    (hg : IsMetricOn g U) (hy : y ∈ U) (v w : EuclideanSpace ℝ (Fin 2)) :
    einsteinTensor g y v w = 0 := by
  set K := sectionalCurvature g y (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  have hK : ∀ u v, LinearIndependent ℝ ![u, v] → sectionalCurvature g y u v = K := fun u v h =>
    ScalarCurvatureSanity.sectionalCurvature_surface hg hy h
  rw [einsteinTensor, hg.ricci_eq hy hK, ScalarCurvatureSanity.scalarCurvature_of_constant hg hy hK]
  norm_num

/-- The unit sphere of dimension `n` has the Einstein tensor `-(n - 1) (n - 2) / 2 g`. -/
theorem einsteinTensor_sphere (y v w : EuclideanSpace ℝ (Fin n)) :
    einsteinTensor (centralMetric 1) y v w =
      -((n - 1) * (n - 2) / 2) * centralMetric 1 y v w := by
  rw [einsteinTensor, RoundSphere.ricci_eq, RoundSphere.scalarCurvature_eq]
  ring

end Published3.Riemannian.EinsteinTensorSanity
