/-
Tests for the Ricci tensor and for positive Ricci curvature.
-/
import Canon.Lemmas.Geometry.SpaceForm.Metric
import Canon.Lemmas.Riemannian.ConstantCurvatureRicci
import Canon.Riemannian.Ricci
import Canon.Riemannian.Witnesses

/-!
# Tests for the Ricci tensor

* The Ricci tensor is the trace of `u ↦ R(u, v) w`; it is symmetric, vanishes for constant
  metrics, is
  unchanged when the metric is multiplied by a constant and does not depend on the coordinates.
* Constant curvature `κ` gives `Ric = (n - 1) κ g`; the product of the hyperbolic plane and a
  line has `Ric = -g` along the plane and `0` along the line.
* At every point of the hyperbolic plane, read on the hyperboloid, `Ric = -g`.
* Projective space with the round metric has positive Ricci curvature in dimension `n ≥ 2`;
  Euclidean space and the hyperboloid do not, and neither does any curve.
-/

namespace Riemannian.RicciSanity

open Bundle
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

section Coordinates

variable {n : ℕ}

/-- A constant metric has Ricci tensor zero. -/
theorem ricci_const (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y v w : EuclideanSpace ℝ (Fin n)) : ricci (fun _ => B) y v w = 0 := by
  simp [ricci, Constant.curvature_eq_zero]

/-- The Ricci tensor is unchanged when the metric is multiplied by a constant. -/
theorem ricci_const_smul {c : ℝ} (hc : c ≠ 0)
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y v w : EuclideanSpace ℝ (Fin n)) : ricci (fun z => c • g z) y v w = ricci g y v w := by
  simp [ricci, LeviCivita.curvature_const_smul hc]

/-- The Ricci tensor of a metric is symmetric. -/
theorem ricci_symm
    {m : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hm : IsMetricOn m U) (hy : y ∈ U) (v w : EuclideanSpace ℝ (Fin n)) :
    ricci m y v w = ricci m y w v := by
  set e : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i 1
  set h := (Matrix.of fun i a => m y (e i) (e a))⁻¹
  have hB : ∀ u, curvature m y u v w - curvature m y u w v = -curvature m y v w u := fun u => by
    have hs : ∀ a b, (fun z => christoffel m z a b) = fun z => christoffel m z b a :=
      fun a b => funext fun z => christoffel_comm hm.symm z a b
    unfold curvature
    rw [hs w v, hs u w, hs v u, christoffel_comm hm.symm y w v, christoffel_comm hm.symm y u w,
      christoffel_comm hm.symm y v u]
    abel
  have hX : ∀ (X : EuclideanSpace ℝ (Fin n)) i, X i = ∑ c, h i c * m y (e c) X := fun X i => by
    have : ∀ c, m y (e c) X = ∑ a, X a * m y (e c) (e a) := fun c => by
      conv_lhs => rw [← (stdBasis n).sum_repr X]
      simp [map_sum, stdBasis_apply, e]
    simp only [this, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_left_comm, ← Finset.mul_sum, hm.sum_inv_mul hy, h, e]
  have hh : ∀ i c, h i c = h c i := fun i c => by
    have : h.transpose = h := by
      simp only [h, Matrix.transpose_nonsing_inv]
      congr 1
      ext a b
      simp [hm.symm y (e a)]
    exact congrFun (congrFun this c) i
  set T := ∑ i, ∑ c, h i c * m y (e c) (curvature m y v w (e i)) with hT
  have h0 : T = -T := by
    conv_lhs => rw [hT, Finset.sum_comm]
    rw [hT, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hh c i, hm.symm y (e i), hm.apply_curvature_swap hy, hm.symm y (e c)]
    ring
  have h1 : ricci m y v w - ricci m y w v = -T := by
    rw [hT, ricci, ricci, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hX, ← PiLp.sub_apply, hB]
    simp [e]
  linarith

/-- The round sphere in central coordinates has `Ric = (n - 1) g`. -/
theorem ricci_sphere (y v w : EuclideanSpace ℝ (Fin n)) :
    ricci (centralMetric 1) y v w = (n - 1) * centralMetric 1 y v w := by
  have hm : IsMetricOn (centralMetric (E := EuclideanSpace ℝ (Fin n)) 1) Set.univ :=
    ⟨isOpen_univ, fun z _ => (contDiffAt_centralMetric (by positivity)).contDiffWithinAt,
      centralMetric_symm 1, fun z _ u hu => centralMetric_pos (by positivity) hu⟩
  rw [hm.ricci_eq (Set.mem_univ y)
    (fun a b hab => sectionalCurvature_centralMetric (by positivity) hab), mul_one]

/-- At the origin the unit two-sphere has `Ric(e₁, e₁) = 1`. -/
theorem ricci_two_sphere :
    ricci (centralMetric 1) (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1) = 1 := by
  rw [ricci_sphere, centralMetric_apply]
  norm_num [EuclideanSpace.inner_single_left]

/-- The product `dr² + e^{2r} dμ² + dλ²` of the hyperbolic plane and a line has Ricci tensor
`-dr² - e^{2r} dμ²`. -/
theorem ricci_product (y : EuclideanSpace ℝ (Fin 3)) :
    ricci (warpedMetric Real.exp fun _ => 1) y (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1) = -1 ∧
      ricci (warpedMetric Real.exp fun _ => 1) y (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 1 1) = -Real.exp (y 0) ^ 2 ∧
      ricci (warpedMetric Real.exp fun _ => 1) y (EuclideanSpace.single 2 1)
        (EuclideanSpace.single 2 1) = 0 := by
  have h : ∀ u v w t : EuclideanSpace ℝ (Fin 3),
      warpedMetric Real.exp (fun _ => 1) y
          (curvature (warpedMetric Real.exp fun _ => 1) y u v w) t =
        -(Real.exp (y 0) * Real.exp (y 0) *
          ((u 0 * v 1 - u 1 * v 0) * (t 0 * w 1 - t 1 * w 0))) := fun u v w t => by
    rw [Warped.curvature_apply Real.contDiff_exp.contDiffAt contDiffAt_const (Real.exp_ne_zero _)
      one_ne_zero]
    simp
  have hc : ∀ X : EuclideanSpace ℝ (Fin 3),
      X 0 = warpedMetric Real.exp (fun _ => 1) y X (EuclideanSpace.single 0 1) ∧
      Real.exp (y 0) ^ 2 * X 1 =
        warpedMetric Real.exp (fun _ => 1) y X (EuclideanSpace.single 1 1) ∧
      X 2 = warpedMetric Real.exp (fun _ => 1) y X (EuclideanSpace.single 2 1) := fun X => by
    simp [warpedMetric_apply]
  have he := Real.exp_ne_zero (y 0)
  have h1 : ∀ X : EuclideanSpace ℝ (Fin 3), X 1 = (Real.exp (y 0) ^ 2)⁻¹ *
      warpedMetric Real.exp (fun _ => 1) y X (EuclideanSpace.single 1 1) := fun X => by
    rw [← (hc X).2.1]
    field_simp
  have hsum : ∀ v w, ricci (warpedMetric Real.exp fun _ => 1) y v w =
      curvature (warpedMetric Real.exp fun _ => 1) y (EuclideanSpace.single 0 1) v w 0 +
        curvature (warpedMetric Real.exp fun _ => 1) y (EuclideanSpace.single 1 1) v w 1 +
        curvature (warpedMetric Real.exp fun _ => 1) y (EuclideanSpace.single 2 1) v w 2 :=
    fun v w => by rw [ricci, Fin.sum_univ_three]
  have h2 : ∀ u v w, curvature (warpedMetric Real.exp fun _ => 1) y u v w 0 = _ :=
    fun u v w => ((hc _).1).trans (h u v w _)
  have h3 : ∀ u v w, curvature (warpedMetric Real.exp fun _ => 1) y u v w 1 = _ :=
    fun u v w => (h1 _).trans (congrArg ((Real.exp (y 0) ^ 2)⁻¹ * ·) (h u v w _))
  have h4 : ∀ u v w, curvature (warpedMetric Real.exp fun _ => 1) y u v w 2 = _ :=
    fun u v w => ((hc _).2.2).trans (h u v w _)
  simp only [hsum, h2, h3, h4]
  simp [pow_two]
  field_simp

/-- The Ricci tensor does not depend on the coordinates. -/
theorem ricci_coordinate_invariant
    {m m' : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {U U' : Set (EuclideanSpace ℝ (Fin n))}
    {τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}
    (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U) (hy' : τ y ∈ U')
    (hτ : ContDiffAt ℝ ∞ τ y) (hp : PullsBackNear m m' τ y) (v w : EuclideanSpace ℝ (Fin n)) :
    ricci m' (τ y) (fderiv ℝ τ y v) (fderiv ℝ τ y w) = ricci m y v w :=
  ricci_pullback hm hm' hy hy' (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp v w

end Coordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- Every chart of the atlas gives the same Ricci tensor at a point. -/
theorem ricciTensor_chart_independent
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {x : M} (hx : x ∈ e.source)
    (v w : TangentSpace (𝓡 n) x) :
    ricciTensor g x v w = ricci (chartMetric g.inner e) (e x)
      (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w) :=
  ricciTensor_eq_ricci g he hx v w

/-- Constant curvature `κ` gives `Ric = (n - 1) κ g`. -/
theorem ricciTensor_of_constant {κ : ℝ} (h : HasConstantCurvature g κ) (x : M)
    (v w : TangentSpace (𝓡 n) x) : ricciTensor g x v w = (n - 1) * κ * g.inner x v w :=
  h.ricciTensor_eq x v w

/-- A metric of constant positive curvature has positive Ricci curvature in dimension `n ≥ 2`. -/
theorem positive_of_constant (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 < κ) (h : HasConstantCurvature g κ) :
    HasPositiveRicciCurvature g := fun x v hv => by
  rw [h.ricciTensor_eq]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (mul_pos (by linarith) hκ) (g.pos x v hv)

/-- A metric of constant curvature at most `0` on a nonempty manifold of positive dimension does
not have positive Ricci curvature. -/
theorem not_positive_of_constant [Nonempty M] (hn : 1 ≤ n) {κ : ℝ} (hκ : κ ≤ 0)
    (h : HasConstantCurvature g κ) : ¬ HasPositiveRicciCurvature g := fun hp => by
  obtain ⟨x⟩ := ‹Nonempty M›
  let i : Fin n := ⟨0, by omega⟩
  have hv : EuclideanSpace.single i (1 : ℝ) ≠ 0 := by simp
  have h0 := hp x (EuclideanSpace.single i (1 : ℝ)) hv
  replace h0 := h0.trans_eq
    (h.ricciTensor_eq x (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)))
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact absurd h0 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) hκ)
    (g.pos x (EuclideanSpace.single i (1 : ℝ)) hv).le))

/-- No metric on a nonempty curve has positive Ricci curvature. -/
theorem not_positive_dimension_one {M : Type*} [TopologicalSpace M] [Nonempty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : M => TangentSpace (𝓡 1) x)) : ¬ HasPositiveRicciCurvature g :=
  not_positive_of_constant le_rfl le_rfl (fun _ _ _ _ u v huv => absurd huv.fintype_card_le_finrank
    (by simp))

/-- Projective space with the metric of the round sphere has positive Ricci curvature in
dimension `n ≥ 2`, with `Ric(v, v) = (n - 1) g(v, v)`. -/
theorem exists_positive (n : ℕ) (hn : 2 ≤ n) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : FinRealProjectiveSpace n => TangentSpace (𝓡 n) x),
      HasPositiveRicciCurvature g ∧
        ∀ x v, ricciTensor g x v v = (n - 1) * g.inner x v v := by
  have h : HasConstantCurvature
      (LocalModels.metric (SpaceForm.isLocalMetric_elliptic (n := n))) 1 :=
    fun e he y hy u v huv => by
      rw [(SpaceForm.isLocalMetric_elliptic (n := n)).sectionalCurvature_chartMetric he hy]
      exact sectionalCurvature_centralMetric (by positivity) huv
  exact ⟨_, positive_of_constant hn one_pos h, fun x v => by rw [h.ricciTensor_eq, mul_one]⟩

/-- At a point of the upper sheet of the hyperboloid the Ricci tensor of the hyperbolic plane is
minus the metric at that point, written in the central projection. -/
theorem ricciTensor_hyperboloid (p : SpaceForm.upperSheet 2) (v w : EuclideanSpace ℝ (Fin 2)) :
    ricciTensor (LocalModels.metric (SpaceForm.isLocalMetric_hyperbolic (n := 2))) p v w =
      -centralMetric (-1) (SpaceForm.centralChart 2 p) v w := by
  have h : HasConstantCurvature
      (LocalModels.metric (SpaceForm.isLocalMetric_hyperbolic (n := 2))) (-1) :=
    fun e he y hy u v huv => by
      rw [(SpaceForm.isLocalMetric_hyperbolic (n := 2)).sectionalCurvature_chartMetric he hy]
      refine sectionalCurvature_centralMetric ?_ huv
      obtain rfl := (SpaceForm.centralChart 2).singletonChartedSpace_mem_atlas_eq rfl e he
      have : ‖y‖ < 1 := mem_ball_zero_iff.1 hy
      nlinarith [norm_nonneg y]
  refine (h.ricciTensor_eq p v w).trans ?_
  norm_num
  rfl

/-- Euclidean space of positive dimension does not have positive Ricci curvature. -/
theorem not_positive_euclidean (n : ℕ) (hn : 1 ≤ n) :
    ¬ HasPositiveRicciCurvature (flatMetric (EuclideanSpace ℝ (Fin n))) :=
  not_positive_of_constant hn le_rfl fun _e he _y hy _u _v huv =>
    SpaceForm.sectionalCurvature_innerSL he hy huv

end Riemannian.RicciSanity
