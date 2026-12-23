/-
Tests for the covariant Riemann curvature tensor.
-/
import Canon.Lemmas.Links3.Riemannian.TensorInner
import Canon.Lemmas.Links3.Riemannian.WarpedRicci
import Canon.Lemmas.Riemannian.CurvatureTensor
import Canon.Published3.Riemannian.RiemannTensor
import Canon.Riemannian.CurvatureNorm
import Canon.Riemannian.Witnesses

/-!
# Tests for the covariant Riemann curvature tensor

* The symmetries of the curvature tensor of a Riemannian metric and the first Bianchi identity.
* The sectional curvature and the norm of the curvature tensor in terms of the components.
* The components in constant curvature, and for the metrics `dr² + f(r)² dμ² + h(r)² dλ²`.
-/

namespace Published3.Riemannian

open _root_.Riemannian

variable {n : ℕ}
  {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}

/-- The curvature tensor changes its sign when the first two indices are exchanged. -/
theorem riemannTensor_swap_left (hg : IsMetricOn g U) (hy : y ∈ U) (i j k l : Fin n) :
    riemannTensor g ![j, i, k, l] y = -riemannTensor g ![i, j, k, l] y := by
  have h : ∀ u v w, curvature g y v u w = -curvature g y u v w := fun u v w => by
    rw [hg.curvature_eq hy, hg.curvature_eq hy]
    abel
  simp [riemannTensor, h (EuclideanSpace.single i 1)]

/-- The curvature tensor changes its sign when the last two indices are exchanged. -/
theorem riemannTensor_swap_right (hg : IsMetricOn g U) (hy : y ∈ U) (i j k l : Fin n) :
    riemannTensor g ![i, j, l, k] y = -riemannTensor g ![i, j, k, l] y :=
  hg.apply_curvature_swap hy _ _ _ _

/-- The first Bianchi identity. -/
theorem riemannTensor_bianchi (hg : IsMetricOn g U) (i j k l : Fin n) :
    riemannTensor g ![i, j, k, l] y + riemannTensor g ![j, k, i, l] y +
      riemannTensor g ![k, i, j, l] y = 0 := by
  have hs : ∀ a b, (fun z => christoffel g z a b) = fun z => christoffel g z b a :=
    fun a b => funext fun z => christoffel_comm hg.symm z a b
  have h : ∀ u v w, curvature g y u v w + curvature g y v w u + curvature g y w u v = 0 := by
    intro u v w
    simp only [curvature]
    rw [hs w v, hs u w, hs v u, christoffel_comm hg.symm y w v, christoffel_comm hg.symm y u w,
      christoffel_comm hg.symm y v u]
    abel
  have := congrArg (fun x => g y x (EuclideanSpace.single l 1)) (h (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1) (EuclideanSpace.single k 1))
  simpa [riemannTensor] using this

/-- The curvature tensor does not change when its two pairs of indices are exchanged. -/
theorem riemannTensor_pair_symm (hg : IsMetricOn g U) (hy : y ∈ U) (i j k l : Fin n) :
    riemannTensor g ![k, l, i, j] y = riemannTensor g ![i, j, k, l] y := by
  have a := fun i j k l => riemannTensor_swap_left hg hy i j k l
  have b := fun i j k l => riemannTensor_swap_right hg hy i j k l
  have c := fun i j k l => riemannTensor_bianchi (y := y) hg i j k l
  linarith [c i j k l, c j k l i, c k l i j, c l i j k, a i j k l, a j k l i, a k l i j, a l i j k,
    b i j k l, b j k l i, b k l i j, b l i j k, a i k j l, b i k j l, a j l k i, b j l k i,
    a k i j l, b k i j l, b l j k i, a l j k i, a j k i l, b j k i l, a k l j i, b k l j i,
    a l i k j, b l i k j, a i j l k, b i j l k]

/-- The sectional curvature of the plane of `∂_i` and `∂_j` is
`R_ijji / (g_ii g_jj - g_ij²)`. -/
theorem sectionalCurvature_eq_riemannTensor (hg : IsMetricOn g U) (hy : y ∈ U) (i j : Fin n) :
    sectionalCurvature g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      riemannTensor g ![i, j, j, i] y /
        (g y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) *
            g y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) -
          g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ^ 2) := by
  rw [riemannTensor_swap_right hg hy]
  rfl

/-- The squared norm of the curvature tensor is the contraction of the tensor with itself. -/
theorem tensorNormSq_riemannTensor (hs : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) :
    tensorNormSq g (riemannTensor g) y = curvatureNormSq g y := by
  have key := CovariantTensor.sum_inverseMetric_form hs hp
  have hr : curvatureNormSq g y = ∑ i, ∑ a, inverseMetric g y i a *
      ∑ j, ∑ b, inverseMetric g y j b * ∑ k, ∑ c, inverseMetric g y k c *
        g y (curvature g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1)) (curvature g y (EuclideanSpace.single a 1)
          (EuclideanSpace.single b 1) (EuclideanSpace.single c 1)) := rfl
  obtain ⟨R, hR⟩ : ∃ R : Fin n → Fin n → Fin n → EuclideanSpace ℝ (Fin n), ∀ i j k,
      curvature g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1) = R i j k := ⟨_, fun _ _ _ => rfl⟩
  have hT : ∀ i j k l, riemannTensor g ![i, j, k, l] y =
      g y (R i j k) (EuclideanSpace.single l 1) := fun i j k l => by rw [← hR]; rfl
  rw [hr, tensorNormSq, CovariantTensor.tensorInner_four]
  simp only [hR, hT]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      CovariantTensor.sum_comm_five _,
    CovariantTensor.sum_comm_five']
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [← Finset.mul_sum, key]

/-- The curvature tensor of a metric of constant curvature `κ` is `κ (g_jk g_il - g_ik g_jl)`. -/
theorem riemannTensor_of_constant (hg : IsMetricOn g U) (hy : y ∈ U) {κ : ℝ}
    (hκ : ∀ u v, LinearIndependent ℝ ![u, v] → sectionalCurvature g y u v = κ) (i j k l : Fin n) :
    riemannTensor g ![i, j, k, l] y =
      κ * (g y (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) *
            g y (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) -
          g y (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) *
            g y (EuclideanSpace.single j 1) (EuclideanSpace.single l 1)) := by
  simp [riemannTensor, hg.curvature_eq_of_sectionalCurvature_eq hy hκ]

/-- On the unit sphere, at the centre of the central projection, `R_1221 = 1` and `R_1212 = -1`. -/
theorem riemannTensor_sphere :
    riemannTensor (centralMetric (E := EuclideanSpace ℝ (Fin 2)) 1) ![0, 1, 1, 0] 0 = 1 ∧
      riemannTensor (centralMetric (E := EuclideanSpace ℝ (Fin 2)) 1) ![0, 1, 0, 1] 0 = -1 := by
  have h : ∀ u v w : EuclideanSpace ℝ (Fin 2), curvature (centralMetric 1) 0 u v w = _ :=
    fun u v w => curvature_centralMetric (by simp) u v w
  simp [riemannTensor, h, centralMetric_apply, EuclideanSpace.inner_single_left]

/-- For the metric `dr² + f(r)² dμ² + h(r)² dλ²` the tensor has the components `R_1221 = -f f''`,
`R_1331 = -h h''` and `R_2332 = -f h f' h'`. -/
theorem riemannTensor_warped {f h : ℝ → ℝ} {y : E3} (hf : ContDiffAt ℝ 2 f (y 0))
    (hh : ContDiffAt ℝ 2 h (y 0)) (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) :
    riemannTensor (warpedMetric f h) ![0, 1, 1, 0] y = -(f (y 0) * deriv (deriv f) (y 0)) ∧
      riemannTensor (warpedMetric f h) ![0, 2, 2, 0] y = -(h (y 0) * deriv (deriv h) (y 0)) ∧
      riemannTensor (warpedMetric f h) ![1, 2, 2, 1] y =
        -(f (y 0) * h (y 0) * (deriv f (y 0) * deriv h (y 0))) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [riemannTensor, Warped.curvature_apply hf hh hf0 hh0]
    ring

end Published3.Riemannian
