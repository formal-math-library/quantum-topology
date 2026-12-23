/-
Proof of the surgery formula for the SO(3) Reshetikhin–Turaev invariant of a surgery on a knot.
-/
import Canon.WRT.SO3.Statements
import Canon.Lemmas.WRT.OddLevelStabilizer
import Canon.Lemmas.WRT.KnotSurgery
import Canon.Lemmas.Diagram.FramedOfPresents
import Canon.Lemmas.Inertia.Diagonal

/-!
# The surgery formula for the SO(3) Reshetikhin–Turaev invariant of a surgery on a knot: proof

The diagram of the knot, with the framing written on its one component, is a surgery diagram of
the manifold.  On it the value of the invariant is a product of three factors: the inverse of the
value of the Kirby colour on the unknot with framing `0`, a power of its value on the unknot with
framing `-1`, and the bracket of the framed knot coloured by the Kirby colour.  The first two are
sums over the colours which are evaluated in closed form at `A = exp(π i / r)`; the third is a sum
over the colours of values of the coloured Jones polynomials.
-/

open scoped Manifold ContDiff

open Complex

namespace WRT

/-- The surgery formula (4.1) of Chen and Yang for the SO(3) Reshetikhin–Turaev invariant of the
surgery on a knot with an integer framing.

Route: Remark 4.2 of Chen and Yang derives (4.1) from Lickorish's formula
`⟨μω⟩_U⁻¹ ⟨μω⟩_{U₋}^σ ⟨μω⟩_{K_p}` by quoting four values at `A = exp(π i / r)`. The notion's value
`WRT.IsSO3Value.diagramValue`, which is `η' κ^(-σ) ⟨μω⟩_{K_p}` with `η' = 2μ` and `κ = ⟨μω⟩_{U₊}`,
equals that formula by `WRT.two_mu_mul_zpow_neg` (because `⟨μω⟩_U⁻¹ = 2μ` and
`⟨μω⟩_{U₊} ⟨μω⟩_{U₋} = 1`, `WRT.mu_mul_colouredStabilizer_one_mul_neg_one`); it is applied to the
diagram of the knot with the framing on its one component: this is a surgery diagram by
`Diagram.PD.IsDiagramOfSphere.isFramedDiagramOfSphere_knot`, it has one component by
`Diagram.PD.IsDiagramOfSphere.card_component`, and `σ = sign p` by
`Matrix.signature_map_intCast_of_subsingleton`. The value `μ = sin(2π/r)/√r` is
`WRT.IsSO3Value.mu`. The value `⟨μω⟩_{U₋} = exp((3/r + (r+1)/4) π i)` is
`WRT.mu_mul_colouredStabilizer_neg_one`, which rests on the Gauss sum
`GaussBinomial.mu_mul_sum_inv_twist`. The value `⟨μω⟩_U⁻¹ = (2/√r) sin(2π/r)` is
`WRT.mu_mul_colouredStabilizer_zero`, which rests on `GaussBinomial.mu_mul_sum`. The value of
`⟨ω⟩_{K_p}` as a sum of values of coloured Jones polynomials is `WRT.colouredSum_of_unique` with
`WRT.eval_coloredJonesRatio`, and `⟨e_n⟩ = (-1)^n sin(2(n+1)π/r)/sin(2π/r)` is
`GaussBinomial.eval_chebyshevS_eq_sin`. The four values are multiplied in
`GaussBinomial.lickorish_knot_sum`; the resulting formula for a framed diagram with one component
is `WRT.lickorish_knot`. Departures: the values are proved here and not quoted from Lickorish; the
framing `p` enters through the twist factors `μ_n^(p - w)` of the colours, as in the notion
`WRT.colouredSum`, and not through a diagram with `p - w` added kinks; the coloured Jones
polynomial is evaluated as a rational function of `A`, which is legitimate because `⟨e_n⟩ ≠ 0` for
`n ≤ r - 2` (`GaussBinomial.eval_chebyshevS_ne_zero`). -/
theorem isSO3Value_surgery_knot_proved
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (p : ℤ)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM 1 M]
    (oM : Manifold.Orientation IM M) (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM)
    (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (P : Diagram.PD) (op : P.Orientation) (hP : P.IsDiagramOfSphere op K) :
    IsSO3Value r M oM
      (2 / r * cexp (-(Int.sign p : ℂ) * (-3 / r - (r + 1) / 4) * Real.pi * I) *
        ∑ n ∈ Finset.range (r - 1), (Real.sin (2 * (n + 1) * Real.pi / r) : ℂ) ^ 2 *
          (-cexp (Real.pi * I / r)) ^ (p * ((n : ℤ) ^ 2 + 2 * n)) *
          RatFunc.eval (algebraMap ℚ ℂ) (cexp (Real.pi * I / r))
            (LinkPoly.coloredJonesRatio P op (n + 1))) := by
  have hF := hP.isFramedDiagramOfSphere_knot p
  have hcard : Fintype.card P.Component = 1 := hP.card_component
  refine ⟨hr, h3, P, op, fun _ => p, ⟨1, ⟨K, fun _ => p⟩, hF, hM⟩, ?_⟩
  obtain ⟨s₀, hs₀⟩ := Fintype.card_eq_one_iff.mp hcard
  have : Unique P.Component := ⟨⟨s₀⟩, hs₀⟩
  have hsig : ((framedLinkingMatrix P op fun _ => p).map (Int.cast : ℤ → ℝ)).signature
      = Int.sign p := by
    rw [Matrix.signature_map_intCast_of_subsingleton _ default]
    simp [framedLinkingMatrix]
  unfold IsSO3Value.diagramValue IsSO3Value.mu
  rw [two_mu_mul_zpow_neg hr h3 (IsSO3Value.root r) rfl, hcard, hsig, pow_one]
  exact (lickorish_knot hr h3 (IsSO3Value.root r) rfl P op hcard p).symm

end WRT
