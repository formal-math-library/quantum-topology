import Canon.VolumeConjecture.KashaevExpansion.Proofs.FiveTwo.Expansion
import Canon.VolumeConjecture.KashaevExpansion.Proofs.FiveTwo.Values
import Canon.VolumeConjecture.KashaevExpansion.Proofs.FiveTwo.Volume
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.Assembly

/-!
# The expansion of the invariant of `5₂`, given its Chern–Simons class

For each of the two diagrams the values of the coloured Jones polynomials of a knot `5₂` have an
expansion whose rate is `ς = potential t₀ u₀ - 3πi/8` at a saddle, or its conjugate.  So the
expansion has the complex volume as rate as soon as the Chern–Simons invariant is `2π Im ς`,
respectively its negative.

## Main results

* `VolumeConjecture.Expansion.FiveTwo.hasKashaevExpansion_word`
* `VolumeConjecture.Expansion.FiveTwo.hasKashaevExpansion_mirror`
-/

noncomputable section

open scoped Manifold Real
open Complex Filter Asymptotics

open Canon.FiveTwo (word kashaevSum IsSaddle potential)

namespace VolumeConjecture.Expansion.FiveTwo

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
  {oU : Manifold.Orientation (𝓡 3) ↥K.complement} {t₀ u₀ : ℂ}

/-- `2π ς` is `v + i c` when `v` and `c` are `2π` times the real and the imaginary part of `ς`. -/
theorem two_pi_mul_eq {ς : ℂ} {v : ℝ} (hv : v = 2 * π * ς.re) :
    2 * π * ς = v + I * ((2 * π * ς.im : ℝ) : ℂ) := by
  conv_lhs => rw [← re_add_im ς]
  rw [hv]
  push_cast
  ring

/-- The root of unity of order `N` as the exponential of a multiple of `1/N`. -/
theorem root_eq_exp (N : ℕ) : Canon.QuantumDilog.root N = exp (2 * π * I / N) := rfl

/-- When the closed word is a diagram of the knot or of its reverse, the rate is `ς`. -/
theorem hasKashaevExpansion_word (hK : Knot.IsFiveTwo K) (hiso : K₀.toSphere.IsotopicB K)
    (hD : word.closureDiagram.Represents K₀.toPeriodOne ∨
      word.closureDiagram.Represents K₀.toPeriodOne.reverse) (hs : IsSaddle t₀ u₀)
    (hcs : Hyperbolic.IsChernSimonsInvariant oU
      (2 * π * (potential t₀ u₀ - 3 * π * I / 8).im)) :
    HasKashaevExpansion K oU := by
  obtain ⟨w, κ, hw, h⟩ := exists_expansion_kashaevSum hs (-(2 * π * I))
  refine ⟨_, _, w, κ, hw, hcs, two_pi_mul_eq (isHyperbolic_and_volume hK hs).2,
    fun d _ => (h d).congr' ?_ .rfl⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [kashaevValue, eval₂_ofLink_word hiso hD hN, root_eq_exp, ← exp_neg, neg_div]

/-- When the mirror image of the closed word is a diagram of the knot or of its reverse, the rate
is the conjugate of `ς`. -/
theorem hasKashaevExpansion_mirror (hK : Knot.IsFiveTwo K) (hiso : K₀.toSphere.IsotopicB K)
    (hD : word.closureDiagram.mirror.Represents K₀.toPeriodOne ∨
      word.closureDiagram.mirror.Represents K₀.toPeriodOne.reverse) (hs : IsSaddle t₀ u₀)
    (hcs : Hyperbolic.IsChernSimonsInvariant oU
      (-(2 * π * (potential t₀ u₀ - 3 * π * I / 8).im))) :
    HasKashaevExpansion K oU := by
  obtain ⟨w, κ, hw, h⟩ := exists_expansion_conj_kashaevSum hs (2 * π * I)
  refine ⟨starRingEnd ℂ (potential t₀ u₀ - 3 * π * I / 8), _, w, κ, hw, hcs, ?_,
    fun d _ => (h d).congr' ?_ .rfl⟩
  · rw [two_pi_mul_eq (v := (Hyperbolic.volume ↥K.complement).toReal)
      (by rw [conj_re]; exact (isHyperbolic_and_volume hK hs).2), conj_im, mul_neg]
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [kashaevValue, eval₂_ofLink_mirror hiso hD hN, root_eq_exp]

end VolumeConjecture.Expansion.FiveTwo
