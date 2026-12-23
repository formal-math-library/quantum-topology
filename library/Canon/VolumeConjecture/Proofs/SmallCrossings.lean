import Canon.VolumeConjecture.Modularity.Proofs.KnotCases
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Assembly
import Canon.VolumeConjecture.Proofs.SpecialCases

/-!
# The volume conjecture for the hyperbolic knots with at most seven crossings

An expansion of the Kashaev invariant whose rate is the complex volume gives the growth that the
volume conjecture asserts.  The hyperbolic knots with at most seven crossings have such an
expansion, so they satisfy the conjecture, with a limit and not only an upper limit.

## Main results

* `FurtherProofs.VolumeConjecture.holdsFor_of_hasKashaevExpansion`
* `FurtherProofs.VolumeConjecture.holdsFor_of_crossingNumber_le_seven`
* `FurtherProofs.VolumeConjecture.exists_limsup_eq_of_crossingNumber_le_seven`: the conclusion
  of `VolumeConjecture.generalVolumeConjecture` for these knots.
* `FurtherProofs.VolumeConjecture.generalized_at_zero_of_crossingNumber_le_seven`: the case
  `a = 0` of `VolumeConjecture.generalizedVolumeConjecture` for these knots.
-/

open scoped Manifold Real
open Filter Topology Metric
open ConjectureProofs.VolumeConjecture VolumeConjecture.Expansion
  VolumeConjecture.Expansion.SignedWord VolumeConjecture.ModularityAux

namespace FurtherProofs.VolumeConjecture

/-- The values at the two conjugate roots have the same absolute value. -/
theorem norm_kashaevValue (K : SphereKnot) (N : ℕ) : ‖kashaevValue K N‖ = ‖value K 1 N‖ := by
  rw [value_one, kashaevValue, ← map_conj_variable, ColoredJones.norm_eval₂_conj]

/-- A sequence asymptotic to `exp (N ς) N^(3/2) w` has the rate `2π Re ς`. -/
theorem tendsto_log_of_tendsto_div {v : ℕ → ℂ} {ς w : ℂ} (hw : w ≠ 0)
    (h : Tendsto (fun N : ℕ =>
      v N / (Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w)) atTop (𝓝 1)) :
    (∀ᶠ N : ℕ in atTop, v N ≠ 0) ∧
      Tendsto (fun N : ℕ => 2 * π / N * Real.log ‖v N‖) atTop (𝓝 (2 * π * ς.re)) := by
  have hne : ∀ᶠ N : ℕ in atTop, v N ≠ 0 :=
    (h.eventually_ne one_ne_zero).mono fun N hN h0 => hN (by rw [h0, zero_div])
  refine ⟨hne, ?_⟩
  have hlog : Tendsto (fun N : ℕ => Real.log
      ‖v N / (Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w)‖) atTop (𝓝 0) := by
    have := h.norm.log (by simp)
    simpa using this
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hlogN : Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have key : Tendsto (fun N : ℕ => 2 * π * (ς.re + 3 / 2 * (Real.log N / N) +
      (Real.log ‖v N / (Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w)‖ +
        Real.log ‖w‖) * ((N : ℝ))⁻¹)) atTop
      (𝓝 (2 * π * (ς.re + 3 / 2 * 0 + (0 + Real.log ‖w‖) * 0))) :=
    ((tendsto_const_nhds.add (hlogN.const_mul _)).add ((hlog.add_const _).mul hinv)).const_mul _
  simp only [mul_zero, add_zero] at key
  refine key.congr' ?_
  filter_upwards [hne, eventually_gt_atTop 0] with N hN h0
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 h0
  have hp : (0 : ℝ) < (N : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hN0 _
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp, Real.log_div (norm_ne_zero_iff.2 hN) (by positivity),
    Real.log_mul (by positivity) (norm_ne_zero_iff.2 hw),
    Real.log_mul (by positivity) hp.ne', Real.log_exp, Real.log_rpow hN0]
  have hre : ((N : ℂ) * ς).re = N * ς.re := by simp
  rw [hre]
  field_simp
  ring

/-- **The expansion of the Kashaev invariant gives the volume conjecture.** -/
theorem holdsFor_of_hasKashaevExpansion {K : SphereKnot} (hK : K.IsHyperbolic)
    {oU : Manifold.Orientation (𝓡 3) ↥K.complement} (h : HasKashaevExpansion K oU) :
    HoldsFor K := by
  obtain ⟨ς, c, w, κ, hw, -, hς, hd⟩ := h
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have herr : Tendsto (fun N : ℕ => ((N : ℝ) ^ (1 + 1))⁻¹) atTop (𝓝 0) := by
    simpa using hinv.pow 2
  have hmain : Tendsto (fun N : ℕ =>
      1 + ∑ i ∈ Finset.Icc 1 1, κ i * (2 * π * Complex.I / N) ^ i) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ => (2 * π * Complex.I / N : ℂ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_natCast).const_mul (2 * π * Complex.I)
    simpa using (h1.const_mul (κ 1)).const_add 1
  have hlim := ((hd 1 le_rfl).trans_tendsto herr).add hmain
  simp only [sub_add_cancel, zero_add] at hlim
  obtain ⟨h0, hrate⟩ := tendsto_log_of_tendsto_div hw hlim
  refine holdsFor_of_isHyperbolic hK (v := 2 * π * ς.re) (h0.mono fun N hN => ?_) ?_ ?_
  · rwa [← norm_ne_zero_iff, ← norm_kashaevValue, norm_ne_zero_iff]
  · simpa only [norm_kashaevValue] using hrate
  · rw [re_rate hς]
    field_simp

/-- **The volume conjecture holds for the hyperbolic knots with at most seven crossings**, with a
limit and not only an upper limit. -/
theorem holdsFor_of_crossingNumber_le_seven {K : SphereKnot}
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h₀ : K₀.toSphere.IsotopicB K)
    (h7 : Knot.crossingNumber K₀ ≤ 7) (hK : K.IsHyperbolic) : HoldsFor K := by
  obtain ⟨x, hx, hxK⟩ := exists_isClosureKnot_atMostSeven h₀ h7 hK
  obtain ⟨oU, hU⟩ := exists_preserves_subtype_val (K := K)
  by_cases hm : x ∈ modularTable
  · exact holdsFor_of_hasKashaevExpansion hK (hasKashaevExpansion_of_isClosureKnot hm hxK hU)
  by_cases h4 : x ∈ tableBraidsFour
  · exact holdsFor_figureEight K (isotopicB_figureEight_of_isClosureKnot h4 hxK)
  have h72 : x ∈ tableBraidsSeven.take 2 := by
    rw [← List.take_append_drop 2 tableBraidsSeven] at hx
    simp only [modularTable, List.mem_append, not_or] at hm hx
    tauto
  refine holdsFor_of_hasKashaevExpansion hK (oU := oU) ?_
  simp only [tableBraidsSeven, List.take_succ_cons, List.take_zero, List.mem_cons,
    List.not_mem_nil, or_false] at h72
  rcases h72 with rfl | rfl
  · exact (isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenTwo.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[0]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 0) (by decide) (by decide)) (.inl rfl)
      (by decide +kernel) hxK hU).2
  · exact (isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenTwo.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[1]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 1) (by decide) (by decide)) (.inl rfl)
      (by decide +kernel) hxK hU).2

/-- The conclusion of `VolumeConjecture.generalVolumeConjecture` for the hyperbolic knots with at
most seven crossings, with the limit. -/
theorem exists_limsup_eq_of_crossingNumber_le_seven {K : SphereKnot}
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h₀ : K₀.toSphere.IsotopicB K)
    (h7 : Knot.crossingNumber K₀ ≤ 7) (hK : K.IsHyperbolic) :
    ∃ L : ℝ,
      limsup
          (fun N : ℕ =>
            ENNReal.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
              (ColoredJones.ofLink K N)‖ₑ / N)
          atTop = L ∧
        ((2 * Real.pi * L : ℝ) : EReal) =
          ((Manifold3.jsjVolume ↥K.complement : ENNReal) : EReal) ∧
        (K.IsHyperbolic →
          Tendsto
              (fun N : ℕ =>
                ENNReal.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                  (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4))
                    (Complex.exp_ne_zero _))
                  (ColoredJones.ofLink K N)‖ₑ / N)
              atTop (𝓝 (L : EReal)) ∧
            Manifold3.jsjVolume ↥K.complement = Hyperbolic.volume ↥K.complement) :=
  (holdsFor_of_crossingNumber_le_seven h₀ h7 hK).exists_limsup_eq

/-- The case `a = 0` of `VolumeConjecture.generalizedVolumeConjecture` for the hyperbolic knots
with at most seven crossings. -/
theorem generalized_at_zero_of_crossingNumber_le_seven {K : SphereKnot}
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h₀ : K₀.toSphere.IsotopicB K)
    (h7 : Knot.crossingNumber K₀ ≤ 7) (hK : K.IsHyperbolic) :
    Hyperbolic.deformedVolume K.carrier 0 ≠ ⊤ ∧
      (∀ᶠ n : ℕ in atTop,
          LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (1 + (0 : ℝ)) / n / 4))
              (Complex.exp_ne_zero _))
            (ColoredJones.ofLink K n) ≠ 0) ∧
        Tendsto
          (fun n : ℕ =>
            2 * Real.pi * (1 + (0 : ℝ)) / n *
              Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (1 + (0 : ℝ)) / n / 4))
                  (Complex.exp_ne_zero _))
                (ColoredJones.ofLink K n)‖)
          atTop (𝓝 (Hyperbolic.deformedVolume K.carrier 0).toReal) :=
  generalized_at_zero K hK (holdsFor_of_crossingNumber_le_seven h₀ h7 hK)

end FurtherProofs.VolumeConjecture
