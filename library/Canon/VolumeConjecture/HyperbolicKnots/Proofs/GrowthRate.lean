import Canon.Bridge.Proofs.KnotPolynomial.Kashaev
import Canon.ColoredJones.KashaevConjecture
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.Assembly

/-!
# Kashaev's conjecture from an asymptotic formula

If the absolute values of Kashaev's invariants are those of a sequence asymptotic to
`C N ^ s exp (N V)` with `C ≠ 0`, and the volume is `2 π Re V`, then Kashaev's conjecture holds.

## Main results

* `KashaevVolumeConjecture.kashaevConjectureFor_iff_tendsto`: the form with coloured Jones
  polynomials and the form with Kashaev's invariants say the same.
* `KashaevVolumeConjecture.kashaevConjectureFor_of_tendsto`
* `KashaevVolumeConjecture.kashaevConjectureFor_of_tendsto_of_le`: up to factors between two powers
  of `N`.
-/

open scoped Manifold Real
open Filter Topology
open VolumeConjecture.Expansion

namespace KashaevVolumeConjecture

/-- A knot of the 3-sphere: the abbreviation `ConjectureProofs.VolumeConjecture.SphereKnot` of the
library again, for files that do not import it. -/
abbrev SphereKnot := Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1

/-- The limit in terms of coloured Jones polynomials is the limit in terms of Kashaev's invariants,
by the theorem of Murakami and Murakami. -/
theorem kashaevConjectureFor_iff_tendsto (K : SphereKnot) :
    ColoredJones.KashaevConjectureFor K ↔
      Tendsto (fun N : ℕ => 2 * π * Real.log ‖Kashaev.ofLink K N‖ / N)
        atTop (𝓝 (Hyperbolic.volume ↥K.complement).toReal) := by
  refine tendsto_congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  rw [ColoredJones.kashaevTerm, Kashaev.ofLink_eq_eval₂_ofLink K hN]

/-- Kashaev's invariants have the absolute values of the coloured Jones polynomials at the conjugate
root. -/
theorem norm_ofLink (K : SphereKnot) {N : ℕ} (hN : N ≠ 0) :
    ‖Kashaev.ofLink K N‖ = ‖kashaevValue K N‖ := by
  rw [kashaevValue, ← map_conj_variable, ColoredJones.norm_eval₂_conj,
    Kashaev.ofLink_eq_eval₂_ofLink K hN]

/-- A sequence asymptotic to `C N ^ s exp (N V)` has the rate `2 π Re V`. -/
theorem tendsto_log_norm_div {v : ℕ → ℂ} {V C : ℂ} {s : ℝ} (hC : C ≠ 0)
    (h : Tendsto (fun N : ℕ => v N / (((N : ℝ) ^ s : ℝ) * Complex.exp (N * V))) atTop (𝓝 C)) :
    Tendsto (fun N : ℕ => 2 * π * Real.log ‖v N‖ / N) atTop (𝓝 (2 * π * V.re)) := by
  have hlog := h.norm.log (norm_ne_zero_iff.2 hC)
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hlogN : Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have key := ((tendsto_const_nhds (x := V.re)).add ((hlogN.const_mul s).add
    (hlog.mul hinv))).const_mul (2 * π)
  simp only [mul_zero, add_zero] at key
  refine key.congr' ?_
  filter_upwards [h.eventually_ne hC, eventually_gt_atTop 0] with N hN h0
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 h0
  have hp : 0 < (N : ℝ) ^ s := Real.rpow_pos_of_pos hN0 _
  have hv : v N ≠ 0 := fun h => hN (by rw [h, zero_div])
  have hre : ((N : ℂ) * V).re = N * V.re := by simp
  rw [norm_div, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hp.le,
    Real.log_div (norm_ne_zero_iff.2 hv) (by positivity), Real.log_mul hp.ne' (by positivity),
    Real.log_exp, Real.log_rpow hN0, hre]
  field_simp
  ring

/-- Factors between two powers of `N` do not change the rate. -/
theorem tendsto_log_div_of_le {v w : ℕ → ℝ} {L : ℝ} (r : ℕ) (hv : ∀ᶠ N : ℕ in atTop, 0 < v N)
    (h : Tendsto (fun N : ℕ => 2 * π * Real.log (v N) / N) atTop (𝓝 L))
    (hw : ∀ᶠ N : ℕ in atTop, v N ≤ N ^ r * w N ∧ w N ≤ N ^ r * v N) :
    Tendsto (fun N : ℕ => 2 * π * Real.log (w N) / N) atTop (𝓝 L) := by
  have hlogN : Tendsto (fun N : ℕ => 2 * π * (r * (Real.log N / N))) atTop (𝓝 0) := by
    simpa using (((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop).const_mul (r : ℝ)).const_mul (2 * π)
  refine h.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hlogN)
  filter_upwards [hv, hw, eventually_gt_atTop 0] with N hv ⟨h1, h2⟩ hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hw0 : 0 < w N := pos_of_mul_pos_right (hv.trans_le h1) (by positivity)
  have h3 := Real.log_le_log hv h1
  have h4 := Real.log_le_log hw0 h2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h3 h4
  rw [Real.dist_eq, ← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hN0,
    abs_of_pos Real.two_pi_pos, ← mul_div_assoc, ← mul_div_assoc]
  gcongr
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Kashaev's conjecture from an asymptotic formula**, up to factors between two powers of `N`. -/
theorem kashaevConjectureFor_of_tendsto_of_le {K : SphereKnot} {v : ℕ → ℂ} {V C : ℂ} {s : ℝ}
    (r : ℕ) (hC : C ≠ 0)
    (h : Tendsto (fun N : ℕ => v N / (((N : ℝ) ^ s : ℝ) * Complex.exp (N * V))) atTop (𝓝 C))
    (hv : ∀ᶠ N : ℕ in atTop,
      ‖v N‖ ≤ N ^ r * ‖Kashaev.ofLink K N‖ ∧ ‖Kashaev.ofLink K N‖ ≤ N ^ r * ‖v N‖)
    (hvol : (Hyperbolic.volume ↥K.complement).toReal = 2 * π * V.re) :
    ColoredJones.KashaevConjectureFor K := by
  rw [kashaevConjectureFor_iff_tendsto, hvol]
  refine tendsto_log_div_of_le r ?_ (tendsto_log_norm_div hC h) hv
  exact (h.eventually_ne hC).mono fun N hN => norm_pos_iff.2 fun h => hN (by rw [h, zero_div])

/-- **Kashaev's conjecture from an asymptotic formula.** -/
theorem kashaevConjectureFor_of_tendsto {K : SphereKnot} {v : ℕ → ℂ} {V C : ℂ} {s : ℝ}
    (hC : C ≠ 0)
    (h : Tendsto (fun N : ℕ => v N / (((N : ℝ) ^ s : ℝ) * Complex.exp (N * V))) atTop (𝓝 C))
    (hv : ∀ᶠ N : ℕ in atTop, ‖Kashaev.ofLink K N‖ = ‖v N‖)
    (hvol : (Hyperbolic.volume ↥K.complement).toReal = 2 * π * V.re) :
    ColoredJones.KashaevConjectureFor K :=
  kashaevConjectureFor_of_tendsto_of_le 0 hC h (hv.mono fun N hN => by simp [hN]) hvol

end KashaevVolumeConjecture
