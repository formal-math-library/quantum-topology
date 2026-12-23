/-
Tests for Perelman's μ-functional.
-/
import Canon.Lemmas.Links3.Riemannian.DiscreteEntropy
import Canon.Published3.Riemannian.MuFunctional
import Canon.Published3.Riemannian.PerelmanEntropy.Sanity

/-!
# Tests for Perelman's μ-functional

* A number is a lower bound of the functional exactly when the entropy of every smooth positive
  density of total mass one is at least this number.
* The functional does not change when the metric and the scale are multiplied by the same number.
* On a closed manifold of constant scalar curvature `R` and volume `V` it is at most
  `τ R + log V - n/2 log (4πτ) - n`, the entropy of the constant density.
* On three points it is zero, the infimum of the Shannon entropy.
-/

namespace Published3.Riemannian.MuFunctionalSanity

open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {τ : ℝ}

/-- The lower bounds of the functional are the numbers below all entropies. -/
theorem coe_le_muFunctional_iff {μ : ℝ} : (μ : EReal) ≤ muFunctional g τ ↔
    ∀ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u → (∀ x, 0 < u x) →
      ∫ x, u x ∂_root_.Riemannian.volumeMeasure g = 1 → μ ≤ entropy g u τ := by
  simp [muFunctional, le_iInf_iff]

/-- On a manifold of constant scalar curvature `R` and finite volume `V` the functional is at most
the entropy of the constant density. -/
theorem muFunctional_le {R V : ℝ} (hτ : 0 < τ) (hR : ∀ x, scalarCurvatureAt g x = R) (hV : 0 < V)
    (hvol : (_root_.Riemannian.volumeMeasure g).real Set.univ = V) : muFunctional g τ ≤
      ((τ * R + Real.log V - n / 2 * Real.log (4 * Real.pi * τ) - n : ℝ) : EReal) := by
  rw [← PerelmanEntropySanity.entropy_const hτ hR hV hvol]
  refine iInf_le_of_le (fun _ => V⁻¹) (iInf_le_of_le contMDiff_const
    (iInf_le_of_le (fun _ => inv_pos.2 hV) (iInf_le_of_le ?_ le_rfl)))
  rw [integral_const, hvol, smul_eq_mul, mul_inv_cancel₀ hV.ne']

/-- One half of the scaling invariance. -/
private theorem muFunctional_scale_le {c : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    muFunctional (_root_.Riemannian.scaleMetric g c) (c * τ) ≤ muFunctional g τ := by
  have h : (ENNReal.ofReal (√c ^ n)).toReal = c ^ ((n : ℝ) / 2) := by
    rw [ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hc.le]
    congr 1
    ring
  refine le_iInf fun u => le_iInf fun hu => le_iInf fun h0 => le_iInf fun h1 => ?_
  rw [← PerelmanEntropySanity.entropy_scale hc hτ u]
  refine iInf_le_of_le (fun x => c ^ (-(n : ℝ) / 2) * u x) (iInf_le_of_le
    ((contDiff_const.mul contDiff_id).contMDiff.comp hu) (iInf_le_of_le
      (fun x => mul_pos (Real.rpow_pos_of_pos hc _) (h0 x)) (iInf_le_of_le ?_ le_rfl)))
  rw [integral_const_mul, _root_.Riemannian.volumeMeasure_scaleMetric hc, integral_smul_measure, h,
    h1, smul_eq_mul, mul_one, ← Real.rpow_add hc, neg_div, neg_add_cancel, Real.rpow_zero]

/-- **Scaling invariance** `μ(c g, c τ) = μ(g, τ)` for `c > 0`. -/
theorem muFunctional_scale {c : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    muFunctional (_root_.Riemannian.scaleMetric g c) (c * τ) = muFunctional g τ := by
  have h : _root_.Riemannian.scaleMetric (_root_.Riemannian.scaleMetric g c) c⁻¹ = g := by
    have h1 : (_root_.Riemannian.scaleMetric (_root_.Riemannian.scaleMetric g c) c⁻¹).inner =
        g.inner := by
      funext x
      ext v w
      refine (_root_.Riemannian.scaleMetric_inner (inv_pos.2 hc) x v w).trans ?_
      rw [_root_.Riemannian.scaleMetric_inner hc, inv_mul_cancel_left₀ hc.ne']
    generalize _root_.Riemannian.scaleMetric (_root_.Riemannian.scaleMetric g c) c⁻¹ = g' at h1
    cases g
    cases g'
    cases h1
    rfl
  refine le_antisymm (muFunctional_scale_le hc hτ) ?_
  have h2 := muFunctional_scale_le (g := _root_.Riemannian.scaleMetric g c) (inv_pos.2 hc)
    (mul_pos hc hτ)
  rwa [h, inv_mul_cancel_left₀ hc.ne'] at h2

attribute [local instance] ChartedSpace.ofDiscreteTopology in
/-- On three points the functional is zero. -/
theorem muFunctional_three_points [IsManifold (𝓡 0) ∞ (Fin 3)] [MeasurableSpace (Fin 3)]
    [BorelSpace (Fin 3)] (g : ContMDiffRiemannianMetric (𝓡 0) ∞ (EuclideanSpace ℝ (Fin 0))
      (fun x : Fin 3 => TangentSpace (𝓡 0) x)) (τ : ℝ) : muFunctional g τ = 0 := by
  refine le_antisymm ?_ (coe_le_muFunctional_iff.2 fun u _ h0 h1 => ?_)
  · have h : Tendsto (fun ε : ℝ => ((Real.negMulLog (1 - 2 * ε) + Real.negMulLog ε +
        Real.negMulLog ε : ℝ) : EReal)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun ε : ℝ => Real.negMulLog (1 - 2 * ε) + Real.negMulLog ε +
          Real.negMulLog ε := by fun_prop
      have h1 : Tendsto (fun ε : ℝ => ((Real.negMulLog (1 - 2 * ε) + Real.negMulLog ε +
          Real.negMulLog ε : ℝ) : EReal)) (𝓝 0) _ := (continuous_coe_real_ereal.comp hc).tendsto 0
      have h2 : Real.negMulLog (1 - 2 * 0) + Real.negMulLog 0 + Real.negMulLog 0 = 0 := by simp
      rw [Function.comp_apply, h2] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
    refine iInf_le_of_le ![1 - 2 * ε, ε, ε] (iInf_le_of_le contMDiff_of_discreteTopology
      (iInf_le_of_le (fun i => ?_) (iInf_le_of_le ?_ ?_)))
    · fin_cases i
      exacts [by simp; linarith [hε.2], hε.1, hε.1]
    · rw [integral_three_points, Fin.sum_univ_three]
      simp
      ring
    · rw [entropy_three_points, Fin.sum_univ_three]
      rfl
  · rw [integral_three_points] at h1
    rw [entropy_three_points]
    exact Finset.sum_nonneg fun i hi => Real.negMulLog_nonneg (h0 i).le
      (h1 ▸ Finset.single_le_sum (fun j _ => (h0 j).le) hi)

end Published3.Riemannian.MuFunctionalSanity
