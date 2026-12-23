import Canon.VolumeConjecture.HyperbolicKnots.Proofs.GrowthRate
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.RootValue
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.SumGrowth
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.Volume

/-!
# Kashaev's conjecture for twist knots

The invariant is an exact sum over the colours, the sum grows as the saddle of its potential, and
the value at the saddle is the volume.

The theorem is due to Sukuse Abe, *Proof of volume conjecture for twist knots* (arXiv 2012.05441).

## Main results

* `KashaevVolumeConjecture.TwistKnots.kashaevConjectureFor_of_isTwistKnot`
-/

open Filter Topology
open scoped Real

namespace KashaevVolumeConjecture.TwistKnots

/-- **Kashaev's conjecture for the twist knots** with at least three full twists. -/
theorem kashaevConjectureFor_of_isTwistKnot {n : ℤ} (hn : 3 ≤ n ∨ n ≤ -3) {K : SphereKnot}
    (h : Knot.IsTwistKnot n K) (hK : K.IsHyperbolic) : ColoredJones.KashaevConjectureFor K := by
  have hB : 11 ≤ |4 * (n : ℝ) - 1| := by
    rw [le_abs]
    obtain hn | hn := hn
    · have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      exact .inl (by linarith)
    · have : (n : ℝ) ≤ -3 := by exact_mod_cast hn
      exact .inr (by linarith)
  obtain ⟨u, hu⟩ := exists_isSaddle (show 4 < |4 * (n : ℝ) - 1| by linarith)
  obtain ⟨C, hC, hlim⟩ := exists_tendsto_twistSum hB hu
  refine kashaevConjectureFor_of_tendsto (div_ne_zero hC (show (2 * π : ℂ) ≠ 0 by
    simp [Real.pi_ne_zero])) ((hlim.div_const (2 * π : ℂ)).congr fun N => div_right_comm _ _ _) ?_
    (hu.toReal_volume_eq (by omega) h hK)
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [norm_ofLink_eq_abs (by omega) h (by omega), norm_div, norm_mul, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, norm_pow, Complex.norm_natCast, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, div_mul_eq_mul_div]

end KashaevVolumeConjecture.TwistKnots
