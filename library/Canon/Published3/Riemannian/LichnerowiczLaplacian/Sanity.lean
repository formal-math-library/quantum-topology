/-
Tests for the Lichnerowicz Laplacian.
-/
import Canon.Lemmas.Riemannian.Coordinate.RicciEvolution
import Canon.Published3.Riemannian.LichnerowiczLaplacian
import Canon.Published3.Riemannian.RoughLaplacian.Sanity
import Canon.Published3.Riemannian.TwoTensor.Sanity

/-!
# Tests for the Lichnerowicz Laplacian

* It vanishes on the metric.
* In a space of constant curvature it is the rough Laplacian plus `2κ (tr(S) g - n S)`.
* For the Euclidean metric it is the sum of the second partial derivatives of each component.
* The Ricci tensor of a Ricci flow satisfies `∂Ric/∂t = Δ_L Ric`.
* For the metric `dr² + r² dμ² + r⁴ dλ²` at `r = 1` the terms of order zero are computed for the
  Ricci tensor and for a tensor that does not commute with it.
-/

namespace Published3.Riemannian.LichnerowiczLaplacianSanity

open _root_.Riemannian TwoTensorSanity

variable {n : ℕ}
  {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {y : EuclideanSpace ℝ (Fin n)}

/-- The Lichnerowicz Laplacian of the metric vanishes. -/
theorem lichnerowiczLaplacian_metric {U : Set (EuclideanSpace ℝ (Fin n))} (hg : IsMetricOn g U)
    (hy : y ∈ U) (j k : Fin n) : lichnerowiczLaplacian g (metricComponents g) ![j, k] y = 0 := by
  have hs := hg.symm y
  have hp := hg.pos y hy
  rw [lichnerowiczLaplacian, curvatureAction_metric hs hp, composeTwoTensors_metric hs hp,
    metric_composeTwoTensors hs hp]
  have h : roughLaplacian (christoffel g) (inverseMetric g) (metricComponents g) ![j, k] y = 0 :=
    RoughLaplacianSanity.roughLaplacian_metric hg hy ![j, k]
  rw [h]
  ring

/-- In a space of constant curvature `κ` the Lichnerowicz Laplacian is
`ΔS + 2κ (tr(S) g - n S)`. -/
theorem lichnerowiczLaplacian_constant (hg : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) {κ : ℝ}
    (h : ∀ u v w, curvature g y u v w = κ • (g y v w • u - g y u w • v)) (S : CovariantTensor n 2)
    (j k : Fin n) :
    lichnerowiczLaplacian g S ![j, k] y =
      roughLaplacian (christoffel g) (inverseMetric g) S ![j, k] y +
        2 * κ * ((∑ i, ∑ l, inverseMetric g y i l * S ![i, l] y) *
          g y (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) - n * S ![j, k] y) := by
  have hr : ∀ a b, ricciComponents g ![a, b] y = (n - 1) * κ * metricComponents g ![a, b] y :=
    fun a b => by
      simp [ricciComponents, metricComponents, ricci, h, Finset.sum_sub_distrib, mul_sub]
      ring
  have h1 : composeTwoTensors g (ricciComponents g) S ![j, k] y = (n - 1) * κ * S ![j, k] y := by
    rw [← metric_composeTwoTensors hg hp S j k]
    simp only [composeTwoTensors, Matrix.cons_val_zero, hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have h2 : composeTwoTensors g S (ricciComponents g) ![j, k] y = (n - 1) * κ * S ![j, k] y := by
    rw [← composeTwoTensors_metric hg hp S j k]
    simp only [composeTwoTensors, Matrix.cons_val_one, hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by simp; ring
  rw [lichnerowiczLaplacian, curvatureAction_constant hg hp h, h1, h2]
  ring

/-- For the Euclidean metric the Lichnerowicz Laplacian is the sum of the second partial derivatives
of each component. -/
theorem lichnerowiczLaplacian_euclidean (S : CovariantTensor n 2) (I : Fin 2 → Fin n) :
    lichnerowiczLaplacian (fun _ => innerSL ℝ) S I y =
      ∑ a, fderiv ℝ (fun z => fderiv ℝ (S I) z (EuclideanSpace.single a 1)) y
        (EuclideanSpace.single a 1) := by
  rw [lichnerowiczLaplacian, RoughLaplacianSanity.roughLaplacian_euclidean]
  simp [curvatureAction, composeTwoTensors, ricciComponents, ricci, curvature,
    Constant.christoffel_eq_zero]

/-- The action of the curvature on the Ricci tensor is a symmetric tensor. -/
theorem riemRic_comm {U : Set (EuclideanSpace ℝ (Fin n))} (hg : IsMetricOn g U) (hy : y ∈ U)
    (j k : Fin n) : Coord.riemRic g j k y = Coord.riemRic g k j y := by
  set R : Fin n → Fin n → Fin n → Fin n → ℝ :=
    fun i a b p => ∑ q, Coord.riem g i a b q y * Coord.gram g y q p with hR
  have h : ∀ a b, Coord.riemRic g a b y = ∑ i, ∑ l, ∑ p, ∑ m, Coord.ginv g i l y *
      Coord.ginv g p m y * R i a b p * Coord.ric g m l y := fun a b => by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Coord.riem_eq_sum_lowered hg hy, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hs : ∀ i a b p, R i a b p = R p b a i := fun i a b p => by
    have h1 : R b p i a = -R p b i a := by
      simp only [hR, Coord.riem_swap g b p, neg_mul, Finset.sum_neg_distrib]
    rw [show R i a b p = R b p i a from Coord.sum_riem_gram_pair hg hy i a b p, h1,
      show R p b i a = -R p b a i from Coord.sum_riem_gram_swap hg hy p b i a, neg_neg]
  rw [h, h]
  calc _ = ∑ i, ∑ p, ∑ l, ∑ m, Coord.ginv g i l y * Coord.ginv g p m y * R i j k p *
        Coord.ric g m l y := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ p, ∑ i, ∑ m, ∑ l, Coord.ginv g i l y * Coord.ginv g p m y * R i j k p *
        Coord.ric g m l y :=
      Finset.sum_comm.trans (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_comm)
    _ = ∑ p, ∑ m, ∑ i, ∑ l, Coord.ginv g i l y * Coord.ginv g p m y * R i j k p *
        Coord.ric g m l y := Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
        rw [hs i j k p, Coord.ric_symm hg hy m l]
        ring

/-- The rough Laplacian of a two-tensor in the notation of the calculations in coordinates. -/
theorem roughLaplacian_eq_lap2 (S : CovariantTensor n 2) (j k : Fin n) :
    roughLaplacian (christoffel g) (inverseMetric g) S ![j, k] y =
      Coord.lap2 g (fun p q => S ![p, q]) j k y := by
  have h2 : ∀ a i j z, connectionDerivative (christoffel g) S ![a, i, j] z =
      Coord.cov2 g (fun p q => S ![p, q]) a i j z := fun a i j z => by
    rw [Coord.cov2, sub_sub]
    exact covariantDerivative_twoTensor S a i j
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg _ ?_
  have ht : Fin.tail (Fin.cons a (Fin.cons b ![j, k]) : Fin 4 → Fin n) = ![b, j, k] := rfl
  have h0 : ∀ l, Function.update ![b, j, k] 0 l = ![l, j, k] := fun l => by
    ext s; fin_cases s <;> rfl
  have h1 : ∀ l, Function.update ![b, j, k] 1 l = ![b, l, k] := fun l => by
    ext s; fin_cases s <;> rfl
  have h3 : ∀ l, Function.update ![b, j, k] 2 l = ![b, j, l] := fun l => by
    ext s; fin_cases s <;> rfl
  have h4 : connectionDerivative (christoffel g) S ![b, j, k] =
      Coord.cov2 g (fun p q => S ![p, q]) b j k := funext fun z => h2 b j k z
  rw [connectionDerivative, ht, Fin.sum_univ_three]
  simp only [h0, h1, h3, h4, h2, Coord.cov3]
  rw [sub_sub, sub_sub, ← add_assoc]
  rfl

/-- The Ricci tensor of a Ricci flow satisfies `∂Ric/∂t = Δ_L Ric`. -/
theorem hasDerivWithinAt_ricci
    {G : ℝ → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin n))} (hG : Coord.IsFlowOn G I U)
    (hI : I.OrdConnected) (hI' : I.Nontrivial) {t : ℝ} (ht : t ∈ I) (hy : y ∈ U) (j k : Fin n) :
    HasDerivWithinAt (fun s => ricciComponents (G s) ![j, k] y)
      (lichnerowiczLaplacian (G t) (ricciComponents (G t)) ![j, k] y) I t := by
  refine (hG.hasDerivWithinAt_ric hI hI' ht hy j k).congr_deriv ?_
  rw [Coord.ricRate, riemRic_comm (hG.isMetricOn t) hy k j, lichnerowiczLaplacian,
    roughLaplacian_eq_lap2]
  change _ = Coord.lap2 (G t) (Coord.ric (G t)) j k y + 2 * Coord.riemRic (G t) j k y -
    Coord.ricSq (G t) j k y - Coord.ricSq (G t) j k y
  ring

/-- The terms of order zero for the Ricci tensor `diag(-2, -2, -4)` of the metric
`dr² + r² dμ² + r⁴ dλ²` at `r = 1` are `diag(8, 8, -16)`. -/
theorem lichnerowiczLaplacian_example_ricci {y : EuclideanSpace ℝ (Fin 3)} (hy : y 0 = 1)
    (j : Fin 3) :
    lichnerowiczLaplacian exampleMetric (ricciComponents exampleMetric) ![j, j] y =
      roughLaplacian (christoffel exampleMetric) (inverseMetric exampleMetric)
        (ricciComponents exampleMetric) ![j, j] y + ![8, 8, -16] j := by
  obtain ⟨h0, h1, h2⟩ := ricci_square_value hy
  rw [lichnerowiczLaplacian, curvatureAction_value hy, if_pos rfl]
  fin_cases j <;> simp [h0, h1, h2] <;> ring

/-- The terms of order zero for the tensor `dr dλ + dλ dr`, which does not commute with the Ricci
tensor: `2 · 2 + 2 + 4` at the indices `r` and `λ`. -/
theorem lichnerowiczLaplacian_example_mixed {y : EuclideanSpace ℝ (Fin 3)} (hy : y 0 = 1) :
    lichnerowiczLaplacian exampleMetric
        (fun I _ => if I = ![0, 2] ∨ I = ![2, 0] then 1 else 0) ![0, 2] y =
      roughLaplacian (christoffel exampleMetric) (inverseMetric exampleMetric)
        (fun I _ => if I = ![0, 2] ∨ I = ![2, 0] then 1 else 0) ![0, 2] y + 10 := by
  simp [lichnerowiczLaplacian, curvatureAction, composeTwoTensors, ricciComponents,
    inverseMetric_exampleMetric hy, ricci_exampleMetric hy, curvature_exampleMetric hy,
    Fin.sum_univ_three, Matrix.one_apply]
  ring

end Published3.Riemannian.LichnerowiczLaplacianSanity
