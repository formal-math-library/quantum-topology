/-
Tests for the closeness of Riemannian metrics.
-/
import Canon.Lemmas.Links3.Riemannian.IdentityChart
import Canon.Lemmas.Riemannian.ConstantCurvatureTensors
import Canon.Published3.Riemannian.CovariantTensor.Sanity
import Canon.Published3.Riemannian.MetricCloseness
import Canon.Published3.Riemannian.TensorInner.Sanity

/-!
# Tests for the closeness of Riemannian metrics

* The metric `c g` is within `ε` of `g` exactly when `√n |c - 1| < ε`.
* At the points `r = 0` the metric `dr² + e^{2r} (dμ² + dλ²)` of hyperbolic space is the metric of
  Euclidean space, but its first derivatives have the squared size `8`.
-/

namespace Published3.Riemannian.MetricClosenessSanity

open scoped Manifold ContDiff Topology
open Bundle Set Filter
open _root_.Riemannian (IsMetricOn scaleMetric)
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

section Coordinates

variable {n m : ℕ}
  {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {y : EuclideanSpace ℝ (Fin n)}

/-- The covariant derivatives of a tensor field that vanishes near a point vanish near the point. -/
private theorem eventually_iteratedCovariantDerivative_eq_zero {S : CovariantTensor n m}
    (hS : ∀ᶠ z in 𝓝 y, ∀ I, S I z = 0) (k : ℕ) :
    ∀ᶠ z in 𝓝 y, ∀ I, iteratedCovariantDerivative g S k I z = 0 := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    filter_upwards [ih.eventually_nhds] with z hz I
    have h0 (J) : iteratedCovariantDerivative g S k J =ᶠ[𝓝 z] fun _ => 0 := hz.mono fun w hw => hw J
    rw [iteratedCovariantDerivative, covariantDerivative, (h0 _).fderiv_eq]
    simp [hz.self_of_nhds]

/-- The squared norm of a tensor field that vanishes at a point is zero there. -/
private theorem tensorNormSq_eq_zero {S : CovariantTensor n m} (hS : ∀ I, S I y = 0) :
    tensorNormSq g S y = 0 := by
  simp [tensorNormSq, tensorInner, hS]

end Coordinates

section Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {s : Set M} {k : ℕ} {ε c : ℝ} {x : M}

/-- The components of the difference are the differences of the components. -/
theorem metricDifference_apply
    {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)}
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (I : Fin 2 → Fin n)
    (z : EuclideanSpace ℝ (Fin n)) : metricDifference h g e I z =
      chartMetric g.inner e z (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1) -
        chartMetric h.inner e z (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1) :=
  rfl

/-- The components of a metric in a chart. -/
private noncomputable abbrev components
    (m : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : CovariantTensor n 2 :=
  fun I z => m z (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)

/-- The difference of `c g` and `g` is `c - 1` times the metric, whose derivatives vanish. -/
theorem metricDifferenceSqAt_scaleMetric (hc : 0 < c) :
    metricDifferenceSqAt g (scaleMetric g c) k x = n * (c - 1) ^ 2 := by
  have hm := _root_.Riemannian.isMetricOn_chartMetric g
    (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
  have hx := mem_chart_target (EuclideanSpace ℝ (Fin n)) x
  set m := chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x) with hmdef
  have hd : metricDifference g (scaleMetric g c) (chartAt (EuclideanSpace ℝ (Fin n)) x) =
      fun I z => (c - 1) * components m I z := by
    funext I z
    rw [metricDifference, _root_.Riemannian.chartMetric_scaleMetric hc]
    simp [sub_mul, hmdef]
  have h0 : tensorNormSq m (fun I z => (c - 1) * components m I z)
      (chartAt (EuclideanSpace ℝ (Fin n)) x x) = n * (c - 1) ^ 2 := by
    have h1 := tensorNormSq_metric (hm.symm _) (hm.pos _ hx)
    have h2 : tensorNormSq m (fun I z => (c - 1) * components m I z)
        (chartAt (EuclideanSpace ℝ (Fin n)) x x) = (c - 1) ^ 2 * tensorNormSq m (components m)
        (chartAt (EuclideanSpace ℝ (Fin n)) x x) := by
      simp only [tensorNormSq, tensorInner, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h2, h1, mul_comm]
  have hpar : ∀ᶠ z in 𝓝 (chartAt (EuclideanSpace ℝ (Fin n)) x x), ∀ I,
      covariantDerivative m (fun I z => (c - 1) * components m I z) I z = 0 := by
    filter_upwards [hm.isOpen.mem_nhds hx] with z hz I
    have h1 := covariantDerivative_metric hm.symm (hm.isInvertible hz)
      ((hm.contDiffAt hz).differentiableAt (by simp)) I
    have h2 : covariantDerivative m (fun I z => (c - 1) * components m I z) I z =
        (c - 1) * covariantDerivative m (components m) I z := by
      simp only [covariantDerivative, mul_sub, Finset.mul_sum]
      congr 1
      · rw [fderiv_const_mul]
        · rfl
        · exact (((hm.contDiffAt hz).differentiableAt (by simp)).clm_apply
            (differentiableAt_const _)).clm_apply (differentiableAt_const _)
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h2]
    exact mul_eq_zero_of_right _ h1
  have hsucc (j : ℕ) : tensorNormSq m (iteratedCovariantDerivative m
      (fun I z => (c - 1) * components m I z) (j + 1))
      (chartAt (EuclideanSpace ℝ (Fin n)) x x) = 0 := by
    refine tensorNormSq_eq_zero fun I => ?_
    have : ∀ j, ∀ᶠ z in 𝓝 (chartAt (EuclideanSpace ℝ (Fin n)) x x), ∀ I,
        iteratedCovariantDerivative m (fun I z => (c - 1) * components m I z) (j + 1) I z = 0 := by
      intro j
      induction j with
      | zero => exact hpar
      | succ j ih => exact eventually_iteratedCovariantDerivative_eq_zero ih 1
    exact (this j).self_of_nhds I
  rw [metricDifferenceSqAt, hd, Finset.sum_range_succ', ← hmdef]
  rw [Finset.sum_eq_zero fun j _ => hsucc j, zero_add]
  exact h0

/-- On a set that is not empty the metric `c g` is within `ε` of `g` exactly when
`√n |c - 1| < ε`. -/
theorem isMetricWithin_scaleMetric_iff (hc : 0 < c) (hs : s.Nonempty) :
    IsMetricWithin g (scaleMetric g c) s k ε ↔ √n * |c - 1| < ε := by
  have h : (n : ℝ) * (c - 1) ^ 2 = (√n * |c - 1|) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), sq_abs]
  constructor
  · rintro ⟨δ, hδ, hle⟩
    obtain ⟨x, hx⟩ := hs
    have h1 := hle x hx
    rw [metricDifferenceSqAt_scaleMetric hc, h] at h1
    exact ((le_abs_self _).trans (abs_le_of_sq_le_sq h1 hδ.1)).trans_lt hδ.2
  · intro hlt
    exact ⟨√n * |c - 1|, ⟨by positivity, hlt⟩, fun x _ => by
      rw [metricDifferenceSqAt_scaleMetric hc, h]⟩

end Manifold

section Hyperbolic

open _root_.Riemannian (flatMetric hyperbolicMetric warpedMetric)

/-- In Euclidean space the squared norm of a tensor is the sum of the squares of its components. -/
private theorem tensorNormSq_innerSL {m : ℕ} (S : CovariantTensor 3 m)
    (y : EuclideanSpace ℝ (Fin 3)) :
    tensorNormSq (fun _ => innerSL ℝ) S y = ∑ I, S I y ^ 2 := by
  have hb : ∀ i j : Fin 3, innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1) =
      if i = j then 1 else 0 := fun i j => by
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]
    simp
  rw [tensorNormSq, CovariantTensor.tensorInner_eq_sum hb]
  simp [CovariantTensor.toForm_single, sq]

/-- The components of the difference of the two metrics. -/
private theorem metricDifference_hyperbolic (x : EuclideanSpace ℝ (Fin 3)) :
    metricDifference (flatMetric (EuclideanSpace ℝ (Fin 3))) hyperbolicMetric
      (chartAt (EuclideanSpace ℝ (Fin 3)) x) = fun I z =>
        if I 0 = I 1 ∧ I 0 ≠ 0 then Real.exp (z 0) ^ 2 - 1 else 0 := by
  have h1 : chartMetric (flatMetric (EuclideanSpace ℝ (Fin 3))).inner
      (chartAt (EuclideanSpace ℝ (Fin 3)) x) = fun _ => innerSL ℝ :=
    IdentityChart.chartMetric_chartAt (fun _ => innerSL ℝ) x
  have h2 : chartMetric hyperbolicMetric.inner (chartAt (EuclideanSpace ℝ (Fin 3)) x) =
      warpedMetric Real.exp Real.exp :=
    IdentityChart.chartMetric_chartAt (warpedMetric Real.exp Real.exp) x
  funext I z
  rw [metricDifference_apply, h1, h2, _root_.Riemannian.warpedMetric_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_left]
  generalize I 0 = i
  generalize I 1 = j
  fin_cases i <;> fin_cases j <;> simp

/-- The difference of the metric `dr² + e^{2r} (dμ² + dλ²)` from the metric of Euclidean space
vanishes for `r = 0`. -/
theorem metricDifferenceSqAt_hyperbolic_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x 0 = 0) :
    metricDifferenceSqAt (flatMetric (EuclideanSpace ℝ (Fin 3))) hyperbolicMetric 0 x = 0 := by
  have h1 : chartMetric (flatMetric (EuclideanSpace ℝ (Fin 3))).inner
      (chartAt (EuclideanSpace ℝ (Fin 3)) x) = fun _ => innerSL ℝ :=
    IdentityChart.chartMetric_chartAt (fun _ => innerSL ℝ) x
  rw [metricDifferenceSqAt, metricDifference_hyperbolic, h1, Finset.sum_range_one,
    tensorNormSq_innerSL]
  refine Finset.sum_eq_zero fun I _ => ?_
  change (if I 0 = I 1 ∧ I 0 ≠ 0 then Real.exp (x 0) ^ 2 - 1 else 0) ^ 2 = 0
  simp [hx]

/-- For `r = 0` the first derivatives of the metric `dr² + e^{2r} (dμ² + dλ²)` have the squared size
`8` with respect to the metric of Euclidean space. -/
theorem metricDifferenceSqAt_hyperbolic_one {x : EuclideanSpace ℝ (Fin 3)} (hx : x 0 = 0) :
    metricDifferenceSqAt (flatMetric (EuclideanSpace ℝ (Fin 3))) hyperbolicMetric 1 x = 8 := by
  have h0 := metricDifferenceSqAt_hyperbolic_zero hx
  have h1 : chartMetric (flatMetric (EuclideanSpace ℝ (Fin 3))).inner
      (chartAt (EuclideanSpace ℝ (Fin 3)) x) = fun _ => innerSL ℝ :=
    IdentityChart.chartMetric_chartAt (fun _ => innerSL ℝ) x
  rw [metricDifferenceSqAt, Finset.sum_range_one] at h0
  rw [metricDifferenceSqAt, Finset.sum_range_succ, Finset.sum_range_one, h0, zero_add,
    metricDifference_hyperbolic, h1, tensorNormSq_innerSL]
  have h2 (a i j : Fin 3) : covariantDerivative (fun _ => innerSL ℝ)
      (fun (I : Fin 2 → Fin 3) z => if I 0 = I 1 ∧ I 0 ≠ 0 then Real.exp (z 0) ^ 2 - 1 else 0)
      ![a, i, j] x = if a = 0 ∧ i = j ∧ i ≠ 0 then 2 else 0 := by
    have h3 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => Real.exp (z 0) ^ 2 - 1)
        ((2 : ℝ) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
      have h4 := (((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
        (x := x)).exp.pow 2).sub_const 1
      simpa [hx] using h4
    rw [covariantDerivative_twoTensor]
    simp only [_root_.Riemannian.Constant.christoffel_eq_zero]
    by_cases hij : i = j ∧ i ≠ 0
    · have h5 : (fun z : EuclideanSpace ℝ (Fin 3) => if (![i, j] 0 : Fin 3) = ![i, j] 1 ∧
          (![i, j] 0 : Fin 3) ≠ 0 then Real.exp (z 0) ^ 2 - 1 else 0) = fun z =>
          Real.exp (z 0) ^ 2 - 1 := funext fun z => if_pos hij
      obtain ⟨rfl, hi⟩ := hij
      rw [h5, h3.fderiv]
      simp [hi, eq_comm]
    · have h5 : (fun z : EuclideanSpace ℝ (Fin 3) => if (![i, j] 0 : Fin 3) = ![i, j] 1 ∧
          (![i, j] 0 : Fin 3) ≠ 0 then Real.exp (z 0) ^ 2 - 1 else 0) = fun _ => 0 :=
        funext fun z => if_neg hij
      rw [h5, if_neg fun h => hij h.2]
      simp
  have h6 (I : Fin 3 → Fin 3) : covariantDerivative (fun _ => innerSL ℝ)
      (fun (I : Fin 2 → Fin 3) z => if I 0 = I 1 ∧ I 0 ≠ 0 then Real.exp (z 0) ^ 2 - 1 else 0)
      I x ^ 2 = ((if I 0 = 0 ∧ I 1 = I 2 ∧ I 1 ≠ 0 then 4 else 0 : ℕ) : ℝ) := by
    have h7 : I = ![I 0, I 1, I 2] := by
      ext s
      fin_cases s <;> rfl
    conv_lhs => rw [h7, h2]
    split_ifs <;> norm_num
  refine (Finset.sum_congr rfl fun I _ => h6 I).trans ?_
  rw [← Nat.cast_sum]
  exact_mod_cast (by decide :
    ∑ I : Fin 3 → Fin 3, (if I 0 = 0 ∧ I 1 = I 2 ∧ I 1 ≠ 0 then 4 else 0) = 8)

end Hyperbolic

end Published3.Riemannian.MetricClosenessSanity
