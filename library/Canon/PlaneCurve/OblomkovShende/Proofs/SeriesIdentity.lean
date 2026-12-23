/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.HilbertSeries
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.LinkLaw
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Milnor

/-!
# The series identity from the link law

In a field into which the Laurent series in `q` over `ℤ[a, a⁻¹]` embed with `a ↦ v`, `q ↦ s⁻¹`,
the link law at one transverse axis gives the series of the link: the exponent sum of the braid
is `μ + n - 1`, and so the power of `v s` left over is `μ - 1`.

## Main statement

* `SkeinStructure.PlaneCurve.unreducedSeries_eq_of_hasLinkLaw`.
-/

open scoped Manifold
open Metric
open LaurentPolynomial (T)

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve Braid Homfly Homfly.FramedAnnulus

variable {K : Type} [Field K] {v s : Kˣ} {φ : LaurentSeries (LaurentPolynomial ℤ) →+* K}

/-- The powers of `q` go to those of `s⁻¹`. -/
theorem map_single_zpow (hs : φ (HahnSeries.single 1 1) = (s : K)⁻¹) (j : ℤ) :
    φ (HahnSeries.single j 1) = (s : K) ^ (-j) := by
  induction j with
  | zero => simp
  | succ i ih =>
    rw [← one_mul (1 : LaurentPolynomial ℤ), ← HahnSeries.single_mul_single, map_mul, ih, hs,
      neg_add, zpow_add₀ s.ne_zero, zpow_neg_one]
  | pred i ih =>
    have h : φ (HahnSeries.single (-i - 1 : ℤ) 1) * φ (HahnSeries.single 1 1) =
        φ (HahnSeries.single (-i : ℤ) 1) := by
      rw [← map_mul, HahnSeries.single_mul_single, one_mul, sub_add_cancel]
    rw [hs, ih, mul_inv_eq_iff_eq_mul₀ s.ne_zero] at h
    rw [h, ← zpow_add_one₀ s.ne_zero]
    congr 1
    ring

/-- The powers of `a` go to those of `v`. -/
theorem map_C_T (hv : φ (HahnSeries.C (T 1)) = (v : K)) (j : ℤ) :
    φ (HahnSeries.C (T j)) = (v : K) ^ j := by
  induction j with
  | zero => simp
  | succ i ih => rw [LaurentPolynomial.T_add, map_mul, map_mul, ih, hv, zpow_add_one₀ v.ne_zero]
  | pred i ih =>
    have h : φ (HahnSeries.C (T (-i - 1 : ℤ))) * φ (HahnSeries.C (T 1)) =
        φ (HahnSeries.C (T (-i : ℤ))) := by
      rw [← map_mul, ← map_mul, ← LaurentPolynomial.T_add, sub_add_cancel]
    rw [hv, ih] at h
    rw [zpow_sub_one₀ v.ne_zero, ← h, mul_inv_cancel_right₀ v.ne_zero]

/-- The link law gives the identity of the series. -/
theorem unreducedSeries_eq_of_hasLinkLaw (R : SkeinReading K v s) (hinj : Function.Injective φ)
    (hv : φ (HahnSeries.C (T 1)) = (v : K)) (hs : φ (HahnSeries.single 1 1) = (s : K)⁻¹)
    {f : convergentSeries} (hread : φ (nestedHilbertSeries f) = R.read (germSeries f))
    (hf0 : MvPowerSeries.constantCoeff f.1 = 0) (hf : Squarefree f) (hlaw : R.HasLinkLaw f)
    {k : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ}
    (hL : IsSingularityLink f L) :
    unreducedSeries L =
      HahnSeries.single (1 - (milnorNumber f : ℤ)) (T ((milnorNumber f : ℤ) - 1)) *
        nestedHilbertSeries f := by
  obtain ⟨n, w, S, hn, hform, hw, hc, hp, -⟩ := exists_rootSystem_parametrizes hf0 hf
  obtain ⟨β, hβ⟩ := S.exists_hasBraid
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective β
  have hu : S.HasBraid (BraidGroup.mk n (FreeGroup.mk g.toWord)) := by
    rw [FreeGroup.mk_toWord]
    exact hβ
  have hq : φ qInvSubQ.val = (s : K) - (s : K)⁻¹ := by simp [qInvSubQ, map_single_zpow hs]
  have hlink := map_unreducedSeries_eq_zpow_milnorNumber_mul_ev φ hv R.v_sq_ne_one hq
    R.isUnknotEvaluation_ev hf0 hf hn hform hw hc hp g.toWord hu hL
  have hval := hlaw n w S hn hw hform hc hp g.toWord hu
  rw [exponentSum_eq_milnorNumber hf0 hf hn hform hw hc hp hu] at hval
  refine hinj ?_
  rw [map_mul, hlink, hread, show (HahnSeries.single (1 - (milnorNumber f : ℤ)))
      (T ((milnorNumber f : ℤ) - 1)) = HahnSeries.C (T ((milnorNumber f : ℤ) - 1)) *
        HahnSeries.single (1 - (milnorNumber f : ℤ)) 1 by simp, map_mul, map_C_T hv,
    map_single_zpow hs, neg_sub]
  refine mul_right_cancel₀ (pow_ne_zero n (mul_ne_zero v.ne_zero s.ne_zero)) ?_
  rw [mul_assoc, hval, add_sub_right_comm, zpow_add₀ v.ne_zero, zpow_add₀ s.ne_zero,
    zpow_natCast, zpow_natCast, mul_pow]
  ring

end SkeinStructure.PlaneCurve

end
