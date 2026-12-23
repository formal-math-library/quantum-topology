/-
The generalised volume conjecture for fundamental shadow links, proved.
-/
import Canon.Topology.Knot.FundamentalShadowLink.Statements
import Canon.Lemmas.FurtherTheory.ShadowLinkJones
import Canon.Lemmas.Topology.FundamentalShadowLink.LinkVolume
import Canon.Lemmas.Topology.FundamentalShadowLink.VolumeLimit

/-!
# The generalised volume conjecture for fundamental shadow links

The growth rate of the leading coefficients is the sum of the volumes of the truncated tetrahedra,
which is the volume of the glued model.  For small parameters every deformed structure has this
volume.
-/

open Filter Real
open scoped Topology

namespace FundamentalShadowLink

/-- The proof of `FundamentalShadowLink.tendsto_log_coloredJonesLeadingAbs`.

Route: Proposition 4.1 is `FundamentalShadowLink.coloredJonesLeadingAbs_eq` with
`FurtherTheory.norm_coloredJonesEval`.  Of Theorem 3.9, the growth in terms of the greatest value
of a Lobachevsky sum is `QuantumGroup.tendsto_log_sixJLeadingAbs_of_isGreatest`, summed over the
vertices in `FundamentalShadowLink.tendsto_log_coloredJonesLeadingAbs_sixjTotal`, and the equality
with the volume of the blocks is `FundamentalShadowLink.BlockModel.sum_volume_eq_sixjTotal`.  The
gluing of the blocks in Proposition 2.8 is
`FundamentalShadowLink.eventually_nonempty_blockModel`.  Departure: that the glued structure
has the deformed volume, which is an infimum over all deformed structures, is not taken from the
rigidity theorem for cone manifolds but proved directly in
`FundamentalShadowLink.eventually_deformedLinkVolume_eq_metricVolume`: the completion of such a
structure is a cone manifold, its ends fix the holonomy up to conjugation, and the developing map of
the model then gives the volume. -/
theorem tendsto_log_coloredJonesLeadingAbs_proved {g : ℕ} (D : FundamentalShadowLink g) :
    ∃ U ∈ 𝓝 (0 : ConnectedComponents D.link → ℝ), ∀ a ∈ U,
      Hyperbolic.deformedLinkVolume D.link a ≠ ⊤ ∧
      ∀ b : ℕ → ConnectedComponents D.link → ℕ,
        (∀ j, Tendsto (fun n : ℕ => (b n j : ℝ) / n) atTop (𝓝 ((1 + a j) / 2))) →
        (∀ᶠ n : ℕ in atTop, D.coloredJonesEval n (fun j => 2 * b n j) ≠ 0) ∧
          Tendsto (fun n : ℕ => 2 * π / n * log ‖D.coloredJonesEval n fun j => 2 * b n j‖)
            atTop (𝓝 (Hyperbolic.deformedLinkVolume D.link a).toReal) := by
  simp only [← norm_ne_zero_iff (a := D.coloredJonesEval _ _), FurtherTheory.norm_coloredJonesEval]
  exact exists_nhds_tendsto_of_eq D (eventually_deformedLinkVolume_eq_metricVolume D)

end FundamentalShadowLink
