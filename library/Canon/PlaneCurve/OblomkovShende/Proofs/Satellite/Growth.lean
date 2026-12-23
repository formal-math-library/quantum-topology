/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.SliceGerm
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.SliceSplit
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.YRegular

/-!
# Roots tending to the origin

A monic polynomial over `ℂ{x}` of degree `n` whose roots all tend to the origin has residue
`y ^ n`, so along each of them the `n`-th power of `y` is bounded by a multiple of `x`.

## Main results

* `SkeinStructure.PlaneCurve.RootSystem.IsSliceRoots.residue_eq_X_pow`.
* `SkeinStructure.PlaneCurve.RootSystem.IsSliceRoots.exists_norm_root_pow_le`.
-/

open Filter Polynomial
open scoped Topology
open SkeinStructure.PlaneGerm

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {n : ℕ} {S : RootSystem n} {P : Polynomial xSeries}

/-- Off the origin the slice is the product over the roots. -/
theorem RootSystem.IsSliceRoots.eventually_slice_eq_prod (hS : S.IsSliceRoots P) :
    ∀ᶠ T in 𝓝[≠] (0 : ℂ), slice P (T ^ S.N) = ∏ i, (X - C (S.root i T)) := by
  filter_upwards [RootSystem.eventually_injective (S := S),
    nhdsWithin_le_nhds (eventually_all.2 hS.2.2)] with T hinj hroot
  exact slice_eq_prod hS.1 hS.2.1 hinj hroot

/-- **The residue is a power of `y`**, when the roots tend to the origin. -/
theorem RootSystem.IsSliceRoots.residue_eq_X_pow (hS : S.IsSliceRoots P) (hc : S.IsCentred) :
    (P.map xExpansion).map PowerSeries.constantCoeff = X ^ n := by
  rw [← slice_zero]
  refine Polynomial.funext fun y => ?_
  have h1 : Tendsto (fun T => (slice P (T ^ S.N)).eval y) (𝓝[≠] 0) (𝓝 ((slice P 0).eval y)) := by
    have h := (analyticAt_slice_eval S.N_pos P (g := fun _ => y) analyticAt_const).continuousAt
    rw [ContinuousAt, zero_pow S.N_pos.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun T => ∏ i, (y - S.root i T)) (𝓝[≠] 0) (𝓝 (y ^ n)) := by
    have h : Tendsto (fun T => ∏ i, (y - S.root i T)) (𝓝 0) (𝓝 (∏ i, (y - S.root i 0))) :=
      tendsto_finsetProd _ fun i _ => tendsto_const_nhds.sub (S.analyticAt i).continuousAt
    simp only [show ∀ i, S.root i 0 = 0 from hc, sub_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at h
    exact h.mono_left nhdsWithin_le_nhds
  rw [eval_pow, eval_X]
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [hS.eventually_slice_eq_prod] with T hT
  simp [hT, eval_prod]

/-- **Along the roots `‖y‖ ^ n` is bounded by a multiple of `‖x‖`.** -/
theorem RootSystem.IsSliceRoots.exists_norm_root_pow_le (hS : S.IsSliceRoots P)
    (hc : S.IsCentred) :
    ∃ C : ℝ, ∀ i, ∀ᶠ T in 𝓝 (0 : ℂ), ‖S.root i T‖ ^ n ≤ C * ‖T ^ S.N‖ := by
  have hres := hS.residue_eq_X_pow hc
  rw [← slice_zero] at hres
  have hbound : ∀ j : Fin n, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), ‖xEval (P.coeff j) x‖ ≤ C * ‖x‖ := fun j => exists_bound_xEval (by
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← germFun_apply_zero, Prod.zero_eq_mk]
    show xEval (P.coeff j) 0 = 0
    rw [← coeff_slice, hres, coeff_X_pow, if_neg (Nat.ne_of_lt j.2)])
  choose C hC hbd using hbound
  refine ⟨∑ j, C j, fun i => ?_⟩
  have ht : Tendsto (fun T : ℂ => T ^ S.N) (𝓝 0) (𝓝 0) :=
    (continuous_pow S.N).tendsto' _ _ (zero_pow S.N_pos.ne')
  have hsmall : ∀ᶠ T in 𝓝 (0 : ℂ), ‖S.root i T‖ ≤ 1 :=
    (S.analyticAt i).continuousAt.norm.eventually_le_const (by simp [hc i])
  filter_upwards [hS.2.2 i, hsmall, eventually_all.2 fun j => ht.eventually (hbd j)]
    with T h0 h1 hx
  have hdeg : (slice P (T ^ S.N)).natDegree < n + 1 :=
    Nat.lt_succ_of_le ((natDegree_slice_le P _).trans hS.2.1.le)
  have hlead : P.coeff n = 1 := by
    have h := hS.1.coeff_natDegree
    rwa [hS.2.1] at h
  rw [eval_eq_sum_range' hdeg, Finset.sum_range_succ, coeff_slice, hlead, xEval_one, one_mul,
    add_comm, add_eq_zero_iff_eq_neg] at h0
  rw [← norm_pow, h0, norm_neg, ← Fin.sum_univ_eq_sum_range
    (fun j => (slice P (T ^ S.N)).coeff j * S.root i T ^ j), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [coeff_slice, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h1)).trans (hx j)

end SkeinStructure.PlaneCurve
