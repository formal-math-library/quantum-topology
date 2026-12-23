/-
Tests for the curvature operator at a point of a Riemannian manifold.
-/
import Canon.Lemmas.Geometry.SpaceForm.Metric
import Canon.Lemmas.Riemannian.ConstantCurvatureTensors
import Canon.Published3.Riemannian.CurvatureOperator.Sanity
import Canon.Published3.Riemannian.CurvatureOperatorAt
import Canon.Published3.Riemannian.RiemannTensor.Sanity

/-!
# Tests for the curvature operator at a point of a Riemannian manifold

* It has the symmetries of a curvature operator and satisfies the first Bianchi identity.
* Its quadratic form on the bivector of a plane is the sectional curvature times four times the
  squared area.
* Every chart of the atlas gives the same tensor, so it does not depend on the chart whether the
  curvature operator is positive.
* In constant curvature `κ` it is `κ / 2` times the square of the metric: positive on projective
  space, zero on flat space, not non-negative on hyperbolic space.
-/

namespace Published3.Riemannian

open Bundle
open scoped Manifold ContDiff
open _root_.Riemannian (IsMetricOn PullsBackNear curvature curvatureLM sectionalCurvature
  HasConstantCurvature centralMetric)
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

section Coordinates

variable {n : ℕ}
  {g g' : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {U U' : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}

/-- The components of the curvature tensor give its values on all vectors. -/
theorem apply_curvature_eq_sum (hg : IsMetricOn g U) (hy : y ∈ U)
    (u v w t : EuclideanSpace ℝ (Fin n)) :
    g y (curvature g y u v w) t =
      ∑ i, ∑ j, ∑ k, ∑ l, riemannTensor g ![i, j, k, l] y * u i * v j * w k * t l := by
  have h := CovariantTensor.sum_smul_single (n := n)
  have h1 : ∀ u v w t, g y (curvatureLM hg hy u v w) t =
      ∑ i, u i * g y (curvatureLM hg hy (EuclideanSpace.single i 1) v w) t := fun u v w t => by
    conv_lhs => rw [← h u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul]
  have h2 : ∀ u v w t, g y (curvatureLM hg hy u v w) t =
      ∑ i, v i * g y (curvatureLM hg hy u (EuclideanSpace.single i 1) w) t := fun u v w t => by
    conv_lhs => rw [← h v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul]
  have h3 : ∀ u v w t, g y (curvatureLM hg hy u v w) t =
      ∑ i, w i * g y (curvatureLM hg hy u v (EuclideanSpace.single i 1)) t := fun u v w t => by
    conv_lhs => rw [← h w]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  have h4 : ∀ u v w t, g y (curvatureLM hg hy u v w) t =
      ∑ i, t i * g y (curvatureLM hg hy u v w) (EuclideanSpace.single i 1) := fun u v w t => by
    conv_lhs => rw [← h t]
    simp only [map_sum, map_smul, smul_eq_mul]
  refine (h1 u v w t).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h3, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h4, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [riemannTensor, _root_.Riemannian.curvatureLM_apply, Matrix.cons_val]
  ring

/-- The quadratic form of a four-tensor after a change of the basis. -/
theorem curvatureQuadraticForm_congr {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommRing R]
    {T : (Fin 4 → ι) → R} {T' : (Fin 4 → κ) → R} (A : Matrix κ ι R)
    (h : ∀ i j k l, T ![i, j, k, l] =
      ∑ a, ∑ b, ∑ c, ∑ d, T' ![a, b, c, d] * A a i * A b j * A c k * A d l) (φ : Matrix ι ι R) :
    curvatureQuadraticForm T φ = curvatureQuadraticForm T' (A * φ * A.transpose) := by
  have hφ : ∀ a b, (A * φ * A.transpose) a b = ∑ j, ∑ i, A a i * φ i j * A b j := fun a b => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  have hι : ∀ F : ι → ι → ι → ι → R, ∑ i, ∑ j, ∑ k, ∑ l, F i j k l =
      ∑ p : ι × ι × ι × ι, F p.1 p.2.1 p.2.2.1 p.2.2.2 := fun F => by
    simp only [Fintype.sum_prod_type]
  have hκ : ∀ F : κ → κ → κ → κ → R, ∑ i, ∑ j, ∑ k, ∑ l, F i j k l =
      ∑ p : κ × κ × κ × κ, F p.1 p.2.1 p.2.2.1 p.2.2.2 := fun F => by
    simp only [Fintype.sum_prod_type]
  rw [curvatureQuadraticForm, curvatureQuadraticForm, hι, hκ]
  simp only [h, hκ, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [(hφ q.1 q.2.1).trans Finset.sum_comm, hφ, ← hι fun i j k l =>
    T' ![q.1, q.2.1, q.2.2.1, q.2.2.2] * A q.1 i * A q.2.1 j * A q.2.2.1 k * A q.2.2.2 l * φ i j *
      φ l k, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- A quadratic form on antisymmetric matrices that is positive in one basis is positive in every
other basis. -/
theorem pos_of_congr {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] {Q : Matrix ι ι ℝ → ℝ}
    {Q' : Matrix κ κ ℝ → ℝ} {A : Matrix κ ι ℝ} {B : Matrix ι κ ℝ} (hBA : B * A = 1)
    (hQ : ∀ φ, Q φ = Q' (A * φ * A.transpose))
    (h : ∀ φ : Matrix κ κ ℝ, φ.transpose = -φ → φ ≠ 0 → 0 < Q' φ) (φ : Matrix ι ι ℝ)
    (hφ : φ.transpose = -φ) (h0 : φ ≠ 0) : 0 < Q φ := by
  rw [hQ]
  refine h _ (by simp [Matrix.transpose_mul, hφ, Matrix.mul_assoc]) fun h1 => h0 ?_
  calc φ = B * A * φ * (B * A).transpose := by rw [hBA, Matrix.transpose_one, one_mul, mul_one]
    _ = B * (A * φ * A.transpose) * B.transpose := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]

/-- The curvature tensor of a metric has the symmetries of a curvature operator. -/
theorem isCurvatureOperator_riemannTensor (hg : IsMetricOn g U) (hy : y ∈ U) :
    IsCurvatureOperator fun I => riemannTensor g I y :=
  ⟨riemannTensor_swap_left hg hy, riemannTensor_pair_symm hg hy⟩

/-- The quadratic form of the curvature tensor on the bivector `u ∧ v` is the sectional curvature
times four times the squared area. -/
theorem curvatureQuadraticForm_riemannTensor (hg : IsMetricOn g U) (hy : y ∈ U)
    {u v : EuclideanSpace ℝ (Fin n)} (huv : LinearIndependent ℝ ![u, v]) :
    curvatureQuadraticForm (fun I => riemannTensor g I y)
        (Matrix.of fun i j => u i * v j - v i * u j) =
      4 * (sectionalCurvature g y u v * (g y u u * g y v v - g y u v ^ 2)) := by
  rw [curvatureQuadraticForm_plane (isCurvatureOperator_riemannTensor hg hy),
    ← apply_curvature_eq_sum hg hy, hg.apply_curvature_swap hy, sectionalCurvature,
    div_mul_cancel₀ _ (_root_.Riemannian.gram_pos _ (hg.symm y) (hg.pos y hy) huv).ne']

/-- A change of the coordinates does not change whether the curvature operator is positive. -/
theorem isPosCurvatureOperator_pullback {τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : IsMetricOn g U) (hg' : IsMetricOn g' U') (hy : y ∈ U) (hy' : τ y ∈ U')
    (hτ : ContDiffAt ℝ 3 τ y) (hp : PullsBackNear g g' τ y) :
    (IsPosCurvatureOperator fun I => riemannTensor g I y) ↔
      IsPosCurvatureOperator fun I => riemannTensor g' I (τ y) := by
  let b := _root_.Riemannian.stdBasis n
  let e := LinearEquiv.ofBijective (fderiv ℝ τ y).toLinearMap
    ⟨_root_.Riemannian.injective_fderiv_of_pullsBack hg hy hp,
      _root_.Riemannian.surjective_fderiv_of_pullsBack hg hy hp⟩
  let A := LinearMap.toMatrix b b e.toLinearMap
  let B := LinearMap.toMatrix b b e.symm.toLinearMap
  have hAB : A * B = 1 := by
    rw [← LinearMap.toMatrix_comp, e.comp_symm, LinearMap.toMatrix_id]
  have hBA : B * A = 1 := by
    rw [← LinearMap.toMatrix_comp, e.symm_comp, LinearMap.toMatrix_id]
  have hA : ∀ a i, A a i = fderiv ℝ τ y (EuclideanSpace.single i 1) a := fun a i => by
    simp only [A, b, LinearMap.toMatrix_apply, _root_.Riemannian.stdBasis_apply]
    rfl
  have hQ := curvatureQuadraticForm_congr (T := fun I => riemannTensor g I y)
    (T' := fun I => riemannTensor g' I (τ y)) A fun i j k l => by
      simp only [hA]
      rw [← apply_curvature_eq_sum hg' hy',
        ← _root_.Riemannian.fderiv_curvature hg hg' hy hy' hτ hp]
      exact hp.self_of_nhds _ _
  refine ⟨fun h => ⟨isCurvatureOperator_riemannTensor hg' hy',
    pos_of_congr hAB (fun φ => ?_) h.pos⟩,
      fun h => ⟨isCurvatureOperator_riemannTensor hg hy, pos_of_congr hBA hQ h.pos⟩⟩
  rw [hQ]
  congr 1
  calc φ = A * B * φ * (A * B).transpose := by rw [hAB, Matrix.transpose_one, one_mul, mul_one]
    _ = _ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- The square of a positive definite form is a positive curvature operator. -/
theorem isPosCurvatureOperator_metric (hg : IsMetricOn g U) (hy : y ∈ U) {κ : ℝ} (hκ : 0 < κ)
    {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i j, G i j = g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :
    IsPosCurvatureOperator fun I => κ * kulkarniNomizu G G I := by
  obtain ⟨b, hb⟩ := CovariantTensor.exists_orthonormal (hg.symm y) (hg.pos y hy)
  let A := b.toMatrix (_root_.Riemannian.stdBasis n)
  have hA : ∀ i j, ∑ a, A a i * A a j = G i j := fun i j => by
    have h : ∀ i, EuclideanSpace.single i 1 = ∑ a, A a i • b a := fun i => by
      rw [← _root_.Riemannian.stdBasis_apply]
      exact (b.sum_repr _).symm
    rw [hG, h i, h j]
    simp [hb, mul_comm]
  have hs := isCurvatureOperator_kulkarniNomizu (h := G) (k := G)
    (Matrix.IsSymm.ext fun i j => by rw [hG, hG, hg.symm]) (Matrix.IsSymm.ext fun i j => by
      rw [hG, hG, hg.symm])
  refine ⟨⟨fun i j k l => by rw [hs.antisymm, mul_neg], fun i j k l => by rw [hs.pair_symm]⟩,
    pos_of_congr (B := (_root_.Riemannian.stdBasis n).toMatrix b) (A := A)
      (Module.Basis.toMatrix_mul_toMatrix_flip _ _) (curvatureQuadraticForm_congr
        (T' := fun I => κ * kulkarniNomizu (1 : Matrix (Fin n) (Fin n) ℝ) 1 I) A
        fun i j k l => ?_) fun φ hφ h0 => ?_⟩
  · have h1 : ∀ a b c d : Fin n, κ * kulkarniNomizu (1 : Matrix (Fin n) (Fin n) ℝ) 1 ![a, b, c, d] *
        A a i * A b j * A c k * A d l =
          2 * κ * ((if a = d then A a i * A d l else 0) * (if b = c then A b j * A c k else 0) -
            (if a = c then A a i * A c k else 0) * (if b = d then A b j * A d l else 0)) := by
      intro a b c d
      rw [kulkarniNomizu_apply]
      simp only [Matrix.one_apply]
      split_ifs <;> ring
    simp only [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_ite, ite_mul, zero_mul, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero]
    simp only [← Finset.sum_mul, hA, kulkarniNomizu_apply]
    ring
  · have := isPosCurvatureOperator_sphere.pos φ hφ h0
    rw [curvatureQuadraticForm_smul] at this ⊢
    nlinarith

end Coordinates

section Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {κ : ℝ}

/-- Property. The curvature operator has the symmetries of a curvature operator. -/
theorem isCurvatureOperator_curvatureOperatorAt (x : M) :
    IsCurvatureOperator (curvatureOperatorAt g x) :=
  isCurvatureOperator_riemannTensor
    (_root_.Riemannian.isMetricOn_chartMetric g (chart_mem_atlas _ x))
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x))

/-- Property. The first Bianchi identity. -/
theorem curvatureOperatorAt_bianchi (x : M) (i j k l : Fin n) :
    curvatureOperatorAt g x ![i, j, k, l] + curvatureOperatorAt g x ![j, k, i, l] +
      curvatureOperatorAt g x ![k, i, j, l] = 0 :=
  riemannTensor_bianchi (_root_.Riemannian.isMetricOn_chartMetric g (chart_mem_atlas _ x)) i j k l

/-- Property. On the bivector `u ∧ v` of a plane the quadratic form of the curvature operator is the
sectional curvature of the plane times four times the squared area of `u` and `v`. -/
theorem curvatureQuadraticForm_curvatureOperatorAt (x : M) {u v : EuclideanSpace ℝ (Fin n)}
    (huv : LinearIndependent ℝ ![u, v]) :
    curvatureQuadraticForm (curvatureOperatorAt g x)
        (Matrix.of fun i j => u i * v j - v i * u j) =
      4 * (sectionalCurvature (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x))
          (chartAt (EuclideanSpace ℝ (Fin n)) x x) u v *
        (g.inner x u u * g.inner x v v - g.inner x u v ^ 2)) := by
  refine (curvatureQuadraticForm_riemannTensor
    (_root_.Riemannian.isMetricOn_chartMetric g (chart_mem_atlas _ x))
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)) huv).trans ?_
  rw [_root_.Riemannian.LocalModels.chartMetric_chartAt g.inner x]
  rfl

/-- Property. In every chart of the atlas the curvature tensor has the same values on the basis of
the tangent space. -/
theorem curvatureOperatorAt_chart {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {x : M} (hx : x ∈ e.source)
    (I : Fin 4 → Fin n) {v : Fin 4 → EuclideanSpace ℝ (Fin n)}
    (hv : ∀ s, v s = mfderiv (𝓡 n) (𝓡 n) e x (EuclideanSpace.single (I s) 1 :
      EuclideanSpace ℝ (Fin n))) :
    curvatureOperatorAt g x I = chartMetric g.inner e (e x)
      (curvature (chartMetric g.inner e) (e x) (v 0) (v 1) (v 2)) (v 3) := by
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  have hl := (chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv (mem_chart_source _ x)
  obtain ⟨h0, h1⟩ := _root_.Riemannian.transition_chartAt he hx
  have hp := _root_.Riemannian.pullsBackNear_chartMetric g hc he hy (by rw [hl]; exact hx)
  have := _root_.Riemannian.fderiv_curvature (_root_.Riemannian.isMetricOn_chartMetric g hc)
    (_root_.Riemannian.isMetricOn_chartMetric g he) hy (by rw [h0]; exact e.map_source hx)
    ((_root_.Riemannian.contDiffAt_transition hc he hy (by rw [hl]; exact hx)).of_le
      (WithTop.coe_le_coe.2 le_top)) hp (EuclideanSpace.single (I 0) 1)
      (EuclideanSpace.single (I 1) 1) (EuclideanSpace.single (I 2) 1)
  refine (hp.self_of_nhds _ _).trans ?_
  rw [this, h0, h1, h1, h1, h1, hv, hv, hv, hv]

/-- Property. It does not depend on the chart whether the curvature operator is positive. -/
theorem isPosCurvatureOperator_chart {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {x : M} (hx : x ∈ e.source) :
    IsPosCurvatureOperator (curvatureOperatorAt g x) ↔
      IsPosCurvatureOperator fun I => riemannTensor (chartMetric g.inner e) I (e x) := by
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  have hl := (chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv (mem_chart_source _ x)
  obtain ⟨h0, -⟩ := _root_.Riemannian.transition_chartAt he hx
  have := isPosCurvatureOperator_pullback (_root_.Riemannian.isMetricOn_chartMetric g hc)
    (_root_.Riemannian.isMetricOn_chartMetric g he) hy (by rw [h0]; exact e.map_source hx)
    ((_root_.Riemannian.contDiffAt_transition hc he hy (by rw [hl]; exact hx)).of_le
      (WithTop.coe_le_coe.2 le_top))
    (_root_.Riemannian.pullsBackNear_chartMetric g hc he hy (by rw [hl]; exact hx))
  rw [h0] at this
  exact this

/-- Value. In constant curvature `κ` the curvature operator is `κ / 2` times the square of the
metric. -/
theorem curvatureOperatorAt_of_constant (hκ : HasConstantCurvature g κ) (x : M)
    {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i j, G i j = g.inner x (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n))
      (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n))) :
    curvatureOperatorAt g x = fun I => κ / 2 * kulkarniNomizu G G I := by
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  have hG' : ∀ i j, chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x)
      (chartAt (EuclideanSpace ℝ (Fin n)) x x) (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = G i j := fun i j => by
    rw [hG, _root_.Riemannian.LocalModels.chartMetric_chartAt g.inner x]
    rfl
  funext I
  obtain ⟨i, j, k, l, rfl⟩ : ∃ i j k l, I = ![i, j, k, l] :=
    ⟨I 0, I 1, I 2, I 3, by ext s; fin_cases s <;> rfl⟩
  rw [curvatureOperatorAt, riemannTensor_of_constant
    (_root_.Riemannian.isMetricOn_chartMetric g (chart_mem_atlas _ x)) hy (hκ.at_chartAt x),
    hG', hG', hG', hG', kulkarniNomizu_apply]
  ring

/-- Value. In positive constant curvature the curvature operator is positive. -/
theorem isPosCurvatureOperator_of_constant (hκ : HasConstantCurvature g κ) (h0 : 0 < κ) (x : M) :
    IsPosCurvatureOperator (curvatureOperatorAt g x) := by
  rw [curvatureOperatorAt_of_constant hκ x fun _ _ => rfl]
  refine isPosCurvatureOperator_metric
    (_root_.Riemannian.isMetricOn_chartMetric g (chart_mem_atlas _ x))
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)) (half_pos h0)
    fun i j => ?_
  rw [_root_.Riemannian.LocalModels.chartMetric_chartAt g.inner x]
  rfl

/-- Value. In negative constant curvature, where there are planes, the curvature operator is not
non-negative. -/
theorem not_isNonnegCurvatureOperator_of_constant (hκ : HasConstantCurvature g κ) (h0 : κ < 0)
    (hn : 1 < n) (x : M) : ¬ IsNonnegCurvatureOperator (curvatureOperatorAt g x) := by
  intro h
  obtain ⟨u, v, huv⟩ : ∃ u v : EuclideanSpace ℝ (Fin n), LinearIndependent ℝ ![u, v] := by
    refine ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, EuclideanSpace.single ⟨1, hn⟩ 1,
      LinearIndependent.pair_iff.2 fun s t hst => ⟨?_, ?_⟩⟩
    · simpa using congrArg (fun z : EuclideanSpace ℝ (Fin n) => z ⟨0, by omega⟩) hst
    · simpa using congrArg (fun z : EuclideanSpace ℝ (Fin n) => z ⟨1, hn⟩) hst
  have h1 := curvatureQuadraticForm_curvatureOperatorAt (g := g) x huv
  rw [hκ.at_chartAt x _ _ huv] at h1
  have h2 := h.nonneg (Matrix.of fun i j => u i * v j - v i * u j) (by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    ring)
  have h3 := _root_.Riemannian.gram_pos (g.inner x) (g.symm x) (g.pos x) huv
  exact (mul_neg_of_pos_of_neg four_pos (mul_neg_of_neg_of_pos h0 h3)).not_ge (h1 ▸ h2)

/-- Example. Projective space, with the metric of the round sphere, has a positive curvature
operator. -/
theorem isPosCurvatureOperator_projective (n : ℕ) (x : FinRealProjectiveSpace n) :
    IsPosCurvatureOperator (curvatureOperatorAt (_root_.Riemannian.LocalModels.metric
      (_root_.SpaceForm.isLocalMetric_elliptic (n := n))) x) :=
  isPosCurvatureOperator_of_constant (κ := 1) (fun e he y hy u v huv => by
    rw [(_root_.SpaceForm.isLocalMetric_elliptic (n := n)).sectionalCurvature_chartMetric he hy]
    exact _root_.Riemannian.sectionalCurvature_centralMetric (by positivity) huv) one_pos x

/-- Example. The curvature operator of Euclidean space is zero. -/
theorem curvatureOperatorAt_euclidean (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    curvatureOperatorAt (_root_.Riemannian.LocalModels.metric
      (_root_.SpaceForm.isLocalMetric_euclidean (n := n))) x = 0 := by
  rw [curvatureOperatorAt_of_constant (κ := 0) (fun e he y hy u v huv => by
    rw [(_root_.SpaceForm.isLocalMetric_euclidean (n := n)).sectionalCurvature_chartMetric he hy]
    exact _root_.Riemannian.sectionalCurvature_centralMetric (by simp) huv) x fun _ _ => rfl]
  funext I
  simp

/-- Example. The curvature operator of hyperbolic space of dimension at least two is not
non-negative. -/
theorem not_isNonnegCurvatureOperator_hyperbolicSpace {n : ℕ} (hn : 1 < n)
    (x : _root_.SpaceForm.upperSheet n) :
    ¬ IsNonnegCurvatureOperator (curvatureOperatorAt (_root_.Riemannian.LocalModels.metric
      (_root_.SpaceForm.isLocalMetric_hyperbolic (n := n))) x) :=
  not_isNonnegCurvatureOperator_of_constant (κ := -1) (fun e he y hy u v huv => by
    have h := _root_.SpaceForm.sectionalCurvature_hyperbolicMetric he hy huv
    rwa [show (fun p : _root_.SpaceForm.upperSheet n => _root_.SpaceForm.hyperbolicMetric p) =
      (_root_.Riemannian.LocalModels.metric
        (_root_.SpaceForm.isLocalMetric_hyperbolic (n := n))).inner from
      funext _root_.SpaceForm.hyperbolicMetric_eq] at h) (by norm_num) hn x

end Manifold

end Published3.Riemannian
