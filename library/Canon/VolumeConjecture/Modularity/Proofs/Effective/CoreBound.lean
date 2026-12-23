/-
The real part of a nearly Gaussian integral over a symmetric set.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.GaussianMoments

/-!
# The core of an effective saddle estimate

On a symmetric compact set `G` let the pairs `± w` of `exp (Re ψ)` be at most Gaussians of decay
`κ`, and on a symmetric part `S` let the even part of `Re ψ` be at least `-N |w|²/2 - E` and the
square of `Im ψ` at most an even `Θ`.  By `cos θ ≥ 1 - θ²/2` and the inequality of the means on
the pairs the real part of the integral of `exp ψ` has an explicit lower bound.

## Main results

* `VolumeConjecture.ModularityAux.le_re_setIntegral_exp`: the bound.
-/

noncomputable section

open MeasureTheory
open scoped Real

namespace VolumeConjecture.ModularityAux

variable {n : ℕ}

/-- The real part of the exponentials of a pair. -/
theorem le_re_exp_add_exp {u v : ℂ} {T : ℝ} (hu : u.im ^ 2 ≤ T) (hv : v.im ^ 2 ≤ T) :
    (Real.exp u.re + Real.exp v.re) * (1 - T / 2) ≤ (Complex.exp u).re + (Complex.exp v).re := by
  rw [Complex.exp_re, Complex.exp_re, add_mul]
  gcongr <;>
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos <;> linarith

/-- **The core bound.** -/
theorem le_re_setIntegral_exp {N κ u : ℝ} (hN : 0 < N) {S G : Set (Fin n → ℝ)}
    (hG : IsCompact G) (hS : MeasurableSet S) (hSG : S ⊆ G) (hGsymm : ∀ w ∈ G, -w ∈ G)
    (hSsymm : ∀ w ∈ S, -w ∈ S) {ψ : (Fin n → ℝ) → ℂ} (hψ : ContinuousOn ψ G)
    {E Θ : (Fin n → ℝ) → ℝ} (hE : ∀ w, 0 ≤ E w) (hΘ : ∀ w, Θ (-w) = Θ w)
    (hintE : Integrable fun w => Real.exp (-(N / 2) * sqSum w) * E w)
    (hintΘ : IntegrableOn (fun w => Real.exp (-(κ * N / 2) * sqSum w) * Θ w) S)
    (hup : ∀ w ∈ G, Real.exp (ψ w).re + Real.exp (ψ (-w)).re ≤
      2 * Real.exp u * Real.exp (-(κ * N / 2) * sqSum w))
    (heven : ∀ w ∈ S, -(N * sqSum w) - 2 * E w ≤ (ψ w).re + (ψ (-w)).re)
    (hodd : ∀ w ∈ S, (ψ w).im ^ 2 ≤ Θ w) :
    (∫ w, Real.exp (-(N / 2) * sqSum w) * (1 - E w)) -
          (∫ w in Sᶜ, Real.exp (-(N / 2) * sqSum w)) -
        Real.exp u * (∫ w in S, Real.exp (-(κ * N / 2) * sqSum w) * Θ w / 2) -
      Real.exp u * (∫ w in G \ S, Real.exp (-(κ * N / 2) * sqSum w)) ≤
    (∫ w in G, Complex.exp (ψ w)).re := by
  set g₁ := fun w : Fin n → ℝ => Real.exp (-(N / 2) * sqSum w)
  set gκ := fun w : Fin n → ℝ => Real.exp (-(κ * N / 2) * sqSum w)
  set Φ := fun w : Fin n → ℝ => (Complex.exp (ψ w)).re
  have hint₁ : Integrable g₁ := by
    simpa [g₁] using integrable_monomial_mul_exp (n := n) hN []
  have hint₁E : Integrable fun w => g₁ w * (1 - E w) :=
    (hint₁.sub hintE).congr (Filter.Eventually.of_forall fun w => by simp [g₁]; ring)
  have hexp : ContinuousOn (fun w => Complex.exp (ψ w)) G :=
    Complex.continuous_exp.comp_continuousOn hψ
  have hΦG : IntegrableOn Φ G :=
    Complex.reCLM.integrable_comp (hexp.integrableOn_compact hG)
  have hneg : Set.MapsTo (fun w : Fin n → ℝ => -w) G G := hGsymm
  have hΦG' : IntegrableOn (fun w => Φ (-w)) G :=
    Complex.reCLM.integrable_comp
      ((hexp.comp continuous_neg.continuousOn hneg).integrableOn_compact hG)
  have hGm : MeasurableSet G := hG.isClosed.measurableSet
  -- symmetrisation
  have hsymm : ∫ w in G, Φ (-w) = ∫ w in G, Φ w := by
    rw [← integral_indicator hGm, ← integral_indicator hGm,
      ← integral_neg_eq_self (μ := (volume : Measure (Fin n → ℝ))) (f := G.indicator Φ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    by_cases h : w ∈ G
    · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (hGsymm w h)]
    · have h' : -w ∉ G := fun h' => h (neg_neg w ▸ hGsymm _ h')
      simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  have hre : (∫ w in G, Complex.exp (ψ w)).re = ∫ w in G, (Φ w + Φ (-w)) / 2 := by
    rw [integral_div, integral_add hΦG hΦG', hsymm, add_self_div_two]
    exact (Complex.reCLM.integral_comp_comm (hexp.integrableOn_compact hG)).symm
  -- on the inner part
  have hin : ∀ w ∈ S,
      g₁ w * (1 - E w) - Real.exp u * (gκ w * Θ w / 2) ≤ (Φ w + Φ (-w)) / 2 := fun w hw => by
    have h1 := le_re_exp_add_exp (hodd w hw) ((hodd _ (hSsymm w hw)).trans_eq (hΘ w))
    set a := (ψ w).re
    set b := (ψ (-w)).re
    have hT : 0 ≤ Θ w := (sq_nonneg _).trans (hodd w hw)
    have h2 : g₁ w * (1 - E w) ≤ Real.exp ((a + b) / 2) := by
      refine le_trans ?_ (Real.exp_le_exp.2 (show -(N / 2) * sqSum w + -E w ≤ (a + b) / 2 by
        linarith [heven w hw]))
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-E w)]) (Real.exp_pos _).le
    have h3 : 2 * Real.exp ((a + b) / 2) ≤ Real.exp a + Real.exp b := by
      rw [show (a + b) / 2 = a / 2 + b / 2 by ring, Real.exp_add,
        show Real.exp a = Real.exp (a / 2) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf,
        show Real.exp b = Real.exp (b / 2) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
      nlinarith [sq_nonneg (Real.exp (a / 2) - Real.exp (b / 2))]
    have h4 := mul_le_mul_of_nonneg_right (hup w (hSG hw)) hT
    simp only [Φ, gκ] at *
    linarith
  -- off the inner part
  have hout : ∀ w ∈ G \ S, -(Real.exp u * gκ w) ≤ (Φ w + Φ (-w)) / 2 := fun w hw => by
    have h : ∀ z : ℂ, -Real.exp z.re ≤ (Complex.exp z).re := fun z => by
      have := abs_le.1 (Complex.abs_re_le_norm (Complex.exp z))
      rw [Complex.norm_exp] at this
      exact this.1
    have := hup w hw.1
    simp only [Φ, gκ]
    linarith [h (ψ w), h (ψ (-w))]
  have hΦ2 : IntegrableOn (fun w => (Φ w + Φ (-w)) / 2) G := (hΦG.add hΦG').div_const 2
  have hκ : IntegrableOn gκ (G \ S) :=
    ((show Continuous gκ by fun_prop).continuousOn.integrableOn_compact hG).mono_set
      Set.sdiff_subset
  have hκΘ : IntegrableOn (fun w => gκ w * Θ w / 2) S := hintΘ.div_const 2
  have hS' : ∫ w, g₁ w * (1 - E w) ≤ (∫ w in S, g₁ w * (1 - E w)) + ∫ w in Sᶜ, g₁ w := by
    rw [← integral_add_compl hS hint₁E, add_le_add_iff_left]
    exact setIntegral_mono_on hint₁E.integrableOn hint₁.integrableOn hS.compl fun w _ =>
      mul_le_of_le_one_right (Real.exp_pos _).le (by linarith [hE w])
  have hsplit : ∫ w in G, (Φ w + Φ (-w)) / 2 =
      (∫ w in S, (Φ w + Φ (-w)) / 2) + ∫ w in G \ S, (Φ w + Φ (-w)) / 2 := by
    rw [← setIntegral_union Set.disjoint_sdiff_right (hGm.diff hS) (hΦ2.mono_set hSG)
      (hΦ2.mono_set Set.sdiff_subset), Set.union_sdiff_cancel hSG]
  have hA := setIntegral_mono_on (hint₁E.integrableOn.sub (hκΘ.const_mul (Real.exp u)))
    (hΦ2.mono_set hSG) hS hin
  have hB := setIntegral_mono_on (hκ.const_mul (Real.exp u)).neg (hΦ2.mono_set Set.sdiff_subset)
    (hGm.diff hS) hout
  simp only [Pi.sub_apply, Pi.neg_apply] at hA hB
  rw [integral_sub hint₁E.integrableOn (hκΘ.const_mul _), integral_const_mul] at hA
  rw [integral_neg, integral_const_mul] at hB
  rw [hre, hsplit]
  linarith

end VolumeConjecture.ModularityAux

end
