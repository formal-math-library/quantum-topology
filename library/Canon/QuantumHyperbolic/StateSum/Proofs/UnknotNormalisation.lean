/-
The state sum of the unknot against the coloured Jones value.
-/
import Canon.QuantumHyperbolic.StateSum.JonesValue
import Canon.QuantumHyperbolic.StateSum.Proofs.UnknotValue
import Canon.Lemmas.ColoredJones.OfLink
import Canon.Lemmas.ColoredJones.TorusKnotLimit

/-!
# The normalisation of the invariant of a knot

The unknot has the coloured Jones value `1` and a D-triangulation with state sum `N⁻²`, so the
equality of the invariant of a knot with that value needs the factor `N²`.

## Main results

* `QuantumHyperbolic.exists_knot_stateSum_ne_jonesValue`: without the factor no root of unity makes
  the two equal.
-/

noncomputable section

open SpineCalculus SpineCalculus.DoubledSphere
open scoped Manifold Real

namespace QuantumHyperbolic

/-- For odd `N ≥ 3` and each orientation some knot has a D-triangulation with trivial character
whose state sum is the coloured Jones value times no `N`-th root of unity. -/
theorem exists_knot_stateSum_ne_jonesValue (μ : TopManifold.ROrientation ℤ 3 S3) (x₀ : S3) (N : ℕ)
    [NeZero N] (hN : Odd N) (hN3 : 3 ≤ N) :
    ∃ (K : Knot.Link (𝓡 3) S3 1)
      (T : DTriangulation S3 K.carrier (1 : FundamentalGroup S3 x₀ →* PSL2)),
        ¬ ∃ ξ : ℂ, ξ ^ N = 1 ∧ stateSum T N μ = ξ * jonesValue K N := by
  obtain ⟨T, hT⟩ := exists_dTriangulation_unknot_stateSum μ x₀ N hN
  refine ⟨Knot.unknot.toSphere, T, fun ⟨ξ, hξ, h⟩ => ?_⟩
  have hJ : jonesValue Knot.unknot.toSphere N = 1 := by
    rw [jonesValue, ColoredJones.ofLink_eq_invert_normalized ColoredJones.isClosure_mk_nil_unknot
      (Knot.Link.IsotopicB.refl _), ColoredJones.normalized_one_nil N NeZero.one_le]
    simp
  rw [hT, hJ, mul_one] at h
  have h1 : ‖ξ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hξ (by omega)
  rw [← h, norm_div, norm_one, norm_pow, Complex.norm_natCast, div_eq_iff (by positivity),
    one_mul] at h1
  have h9 : (3 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by gcongr; exact_mod_cast hN3
  norm_num at h9
  linarith

end QuantumHyperbolic

end
