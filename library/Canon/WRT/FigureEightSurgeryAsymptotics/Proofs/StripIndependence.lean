import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CuspExact
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugePeriod
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Complex
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.StripCusp

/-!
# Independence of the deformed gauge

Two deformed gauges with the same parameter and periods differ by a map that the figure-eight
group moves up to sign and whose corner has a periodic logarithm high above the cusp, so their
integrals over a fundamental domain agree up to periods.

## Main results

* `WRT.FigureEightAsymptotics.hasGaugeIndependence`
-/

noncomputable section

open MeasureTheory Complex Set Filter Topology
open scoped Real ContDiff MatrixGroups

namespace WRT.FigureEightAsymptotics

open Hyperbolic Hyperbolic.UpperHalfSpace
open VolumeConjecture.Expansion
open SpineCalculus.InfinitesimalRigidity (cuspTranslation)

variable {v U W : ℂ} {g : UpperHalfSpace → SL(2, ℂ)}

/-- The group moves a deformed gauge by constant matrices on the left. -/
theorem IsStripGauge.exists_moved (hg : IsStripGauge v U W g) (γ : complementGroup)
    (p : UpperHalfSpace) :
    ∃ a c : SL(2, ℂ), moebius a = γ ∧ ∀ᶠ q in 𝓝 p, g q = c * g (moebius a q) := by
  obtain ⟨a, ha⟩ := complementGroup_le_orientationPreserving γ.2
  set d := g (γ • p) * (g p)⁻¹ with hd
  have hh : stripHolonomy v γ = moebius d := by
    rw [hd, map_mul, map_inv, hg.2.1 γ p, mul_inv_cancel_right]
  refine ⟨a, d⁻¹, ha, ?_⟩
  have hc := continuous_of_gaugeEntries hg.1.continuousOn
  have hφ : Continuous fun q => d⁻¹ * g (γ.1 q) :=
    continuous_const.mul (hc.comp γ.1.continuous)
  have hne : d⁻¹ * g (γ.1 p) ≠ -g p := by
    rw [show g (γ.1 p) = g (γ • p) from rfl, hd, mul_inv_rev, inv_inv, inv_mul_cancel_right]
    exact ne_neg_self _
  filter_upwards [(isOpen_ne_fun hφ (continuous_specialLinearGroup_neg.comp hc)).mem_nhds hne]
    with q hq
  rw [ha]
  refine ((eq_or_eq_neg_of_moebius_eq ?_).resolve_right hq).symm
  rw [map_mul, map_inv, show moebius (g (γ.1 q)) = _ from hg.2.1 γ q, hh, inv_mul_cancel_left]

/-- A function with the periods of the cusp is invariant above height one. -/
theorem smul_eq_of_periodic {T : ℝ} (hT : 1 ≤ T) {L : ℂ × ℝ → ℂ}
    (hL : ∀ y : ℂ × ℝ, T < y.2 →
      L (y.1 + 1, y.2) = L y ∧ L (y.1 - 2 * Real.sqrt 3 * I, y.2) = L y)
    (γ : complementGroup) (p : UpperHalfSpace) (hp : T < p.t) (hγp : T < (γ • p).t) :
    (γ • p).t = p.t ∧ L (coords (γ • p)) = L (coords p) := by
  obtain ⟨-, l, hl⟩ := isCuspSystem_complementGroup.eq_of_mem () () γ.1 γ.2 p
    (hT.trans_lt hp) (by simpa using hT.trans_lt (show T < (γ.1 p).t from hγp))
  have e : γ • p = translation l p := by
    rw [← cuspTranslation_one l, ← hl]
    rfl
  obtain ⟨m, n, rfl⟩ := (cuspTranslation_mem_complementGroup_iff l).1 (hl ▸ γ.2)
  refine ⟨by rw [e, translation_apply_t], ?_⟩
  have h1 : Function.Periodic (fun z => L (z, p.t)) 1 := fun z => (hL (z, p.t) hp).1
  have h2 : Function.Periodic (fun z => L (z, p.t)) (2 * Real.sqrt 3 * I) := fun z => by
    simpa using (hL (z + 2 * Real.sqrt 3 * I, p.t) hp).2.symm
  rw [e]
  show L ((translation _ p).z, (translation _ p).t) = L (p.z, p.t)
  rw [translation_apply_z, translation_apply_t]
  simpa [cuspPeriods] using ((h1.int_mul m).add_period (h2.int_mul n)) p.z

variable {F : Set UpperHalfSpace}

/-- **Independence of the deformed gauge.** -/
theorem hasGaugeIndependence (hF : IsFundamentalDomain complementGroup F) :
    HasGaugeIndependence F := by
  intro v U W g g' hg hg'
  obtain ⟨T₁, l, hT₁, hl, hgl, hlper⟩ := hg.2.2
  obtain ⟨T₂, l', hT₂, hl', hgl', hlper'⟩ := hg'.2.2
  set T := max (max T₁ T₂) 1
  have hTT₁ : T₁ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTT₂ : T₂ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hT : (1 : ℝ) ≤ T := le_max_right _ _
  set f := fun q => (g q)⁻¹ * g' q with hfd
  set L := fun y => l' y - l y with hLd
  have hfc : ContDiffOn ℝ ∞ (gaugeEntries f) {x | 0 < x.2} :=
    contDiffOn_gaugeEntries_mul (contDiffOn_gaugeEntries_inv hg.1) hg'.1
  have hor : ∀ γ ∈ complementGroup, ∃ a, moebius a = γ := complementGroup_le_orientationPreserving
  have hfγ : ∀ (γ : complementGroup) (p : UpperHalfSpace),
      f (γ • p) = f p ∨ f (γ • p) = -f p := by
    intro γ p
    refine eq_or_eq_neg_of_moebius_eq ?_
    simp only [hfd, map_mul, map_inv, hg.2.1 γ p, hg'.2.1 γ p]
    group
  have hentry : ∀ (k : UpperHalfSpace → SL(2, ℂ)) (y : ℂ × ℝ) (hy : 0 < y.2) (i j : Fin 2),
      gaugeEntries k y i j = k (UpperHalfSpace.mk y.1 y.2 hy) i j := fun k y hy i j => by
    simp [gaugeEntries, hy]
  have htri : ∀ y : ℂ × ℝ, T < y.2 →
      (gaugeEntries g y 1 0 = 0 ∧ gaugeEntries g y 0 0 = exp (l y)) ∧
      (gaugeEntries f y 1 0 = 0 ∧ gaugeEntries f y 0 0 = exp (L y)) := by
    intro y hy
    have hy0 : 0 < y.2 := (one_pos.trans_le hT).trans hy
    obtain ⟨a1, a2⟩ := hgl (UpperHalfSpace.mk y.1 y.2 hy0) (hTT₁.trans_lt hy)
    obtain ⟨b1, b2⟩ := hgl' (UpperHalfSpace.mk y.1 y.2 hy0) (hTT₂.trans_lt hy)
    have a3 : (g (UpperHalfSpace.mk y.1 y.2 hy0) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = exp (-l y) := by
      have hdet := Matrix.SpecialLinearGroup.det_coe (g (UpperHalfSpace.mk y.1 y.2 hy0))
      rw [Matrix.det_fin_two, a1, a2, mul_zero, sub_zero] at hdet
      rw [exp_neg]
      exact eq_inv_of_mul_eq_one_right hdet
    simp only [hentry _ y hy0, hfd, hLd, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
    refine ⟨⟨a1, a2⟩, ?_, ?_⟩ <;> simp [a1, b1, a3, b2, sub_eq_neg_add, exp_add]
  obtain ⟨V, hu⟩ := exists_isUnfolding_complementGroup
  have hcov : ∀ M, ∃ K, IsCompact K ∧ ∀ p : UpperHalfSpace,
      (∃ γ : complementGroup, γ • p ∈ K) ∨ ∃ γ : complementGroup, M < (γ • p).t := by
    intro M
    obtain ⟨K, hK, hKcov⟩ := isCuspSystem_complementGroup.exists_isCompact_above fun _ => M
    refine ⟨K, hK, fun p => ?_⟩
    obtain ⟨x, hx, h | ⟨-, h⟩⟩ := hKcov p
    · exact Or.inl ⟨⟨x, hx⟩, h⟩
    · exact Or.inr ⟨⟨x, hx⟩, show M < (x p).t by simpa using h⟩
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hadd := setIntegral_chernSimonsDensity_mul_of_cusp (L := L) hu hor hF
    (one_pos.trans_le hT) hcov hg.1 hfc hg.exists_moved hfγ
    ((hl.of_le h2).mono fun y hy => hTT₁.trans_lt hy)
    (((hl'.of_le h2).mono fun y hy => hTT₂.trans_lt hy).sub
      ((hl.of_le h2).mono fun y hy => hTT₁.trans_lt hy))
    (fun y hy => (htri y hy).1) (fun y hy => (htri y hy).2) <|
    smul_eq_of_periodic hT (L := L) fun y hy => by
      obtain ⟨p1, p2⟩ := hlper y (hTT₁.trans_lt hy)
      obtain ⟨q1, q2⟩ := hlper' y (hTT₂.trans_lt hy)
      constructor <;> show l' _ - l _ = l' y - l y
      · rw [p1, q1, add_sub_add_right_eq_sub]
      · rw [p2, q2, add_sub_add_right_eq_sub]
  obtain ⟨K, hK, hKcov⟩ := hcov T
  obtain ⟨k, hk⟩ := exists_int_of_periodic hu hor hF (hfc.of_le h2) hfγ hK fun p hp => by
    obtain ⟨γ, hγ⟩ := (hKcov p).resolve_left fun ⟨γ, hγ⟩ => hp γ hγ
    have h10 : (f (γ • p)) 1 0 = 0 := by
      have := (htri (coords (γ • p)) hγ).2.1
      rwa [gaugeEntries_coords] at this
    rcases hfγ γ p with e | e <;> simp only [e, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.neg_apply, neg_eq_zero] at h10 <;> exact h10
  unfold chernSimonsIntegral
  rw [show (fun p : UpperHalfSpace => (p.z, p.t)) = coords from rfl,
    setIntegral_image_coords _ hF.nullMeasurableSet,
    setIntegral_image_coords _ hF.nullMeasurableSet]
  refine mem_periodGroup.2 ⟨-k, ?_⟩
  simp only [hfd, mul_inv_cancel_left] at hadd
  rw [hadd, sub_add_cancel_left, neg_re, hk, Int.cast_neg, neg_mul]

end WRT.FigureEightAsymptotics

end
