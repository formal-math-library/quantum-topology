/-
Proof of Ohtsuki's asymptotics of the quantum invariants of surgeries on the figure-eight knot.
-/
import Canon.WRT.FigureEightSurgeryAsymptotics.Statements
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Lattice
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Volume
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.ChernSimons
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.FillingPullback

/-!
# Quantum invariants of integral surgeries on the figure-eight knot: proof
-/

open scoped Manifold ContDiff Real Topology ComplexConjugate

open Filter Asymptotics

namespace WRT

open FigureEightAsymptotics

/-- **Ohtsuki's asymptotics for surgeries on the figure-eight knot**: the surgery with the slope `p`
is hyperbolic exactly for `5 ≤ |p|`, has `SO(3)` invariants at every odd level from `3` on, and then
`τ r` is `w r^(3/2) exp (r (Vol + i c) / 4π) (1 + O(1/r))`.

Route: Ohtsuki's method as set out by Wong–Yang, with these lemmas for what they cite. Thurston's
classification of the hyperbolic fillings: `nonempty_completeStructure_iff`, through
`Hyperbolic.figureEight_dehnSurgery_hyperbolic_iff_proved`; his solution of the gluing equations:
`exists_isSaddle`, unique by `IsSaddle.unique`. The surgery formula and Habiro's formula:
`isSO3Value_surgeryValue` and `eq_surgeryValue`, through `WRT.isSO3Value_surgery_knot_proved` and
`VolumeConjecture.eval₂_ofLink_figureEight`. The growth of the quantum factorials
(Garoufalidis–Le, Detcherry–Kalfagianni): `eventually_abs_inv_sineProduct_le`. Faddeev's quantum
dilogarithm: `surgeryValue_eq` and `latticeTerm_eq_boxSummand`; for the inversion of the dilogarithm
stands Landen's identity, `VolumeConjecture.Expansion.dilog_one_sub_inv`. The saddle point method:
`exists_isBigO_saddle_integral`, used in `hasLatticeAsymptotic_of_dominance`; that the Hessian is
not singular enters as `VolumeConjecture.Expansion.integral_exp_saddleForm_ne_zero`. The critical
value as the complex volume (Neumann–Zagier, Yoshida): `toReal_volume_eq_re_potential` and
`isChernSimonsInvariant_of_fill` with `exists_isStripGauge_of_isSurgery`. Departures: in place of
Poisson summation and the estimates of the Fourier coefficients the cells of the lattice are
shifted (`exists_isBigO_sum_sub_integral`); in place of the volume bound of
Futer–Kalfagianni–Purcell with a numerical check of the small slopes stand the inequalities of
`exists_dominance_of_six_le` and, for the slope five, which Wong–Yang leave out,
`exists_dominance_five`; the Chern–Simons invariant is computed from its definition by variation
from the complete structure. -/
theorem ohtsuki_figureEightSurgery_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB Knot.figureEight.toSphere) (p : ℤ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM) :
    (Nonempty (Hyperbolic.CompleteStructure M) ↔ 5 ≤ |p|) ∧
      (∀ r : ℕ, Odd r → 3 ≤ r → ∃ z : ℂ, IsSO3Value r M oM z) ∧
        ∀ τ : ℕ → ℂ,
          (∀ r : ℕ, Odd r → 3 ≤ r → ∃ z : ℂ, IsSO3Value r M oM z ∧
            τ r = conj z / ((2 * Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ)) →
          5 ≤ |p| →
            (∃ (w : ℂ) (c : ℝ), w ≠ 0 ∧ Hyperbolic.IsChernSimonsInvariant oM c ∧
              (fun r : ℕ => τ r / (w * ((r : ℝ) ^ (3 / 2 : ℝ) : ℝ) *
                  Complex.exp (r * ((Hyperbolic.volume M).toReal + Complex.I * c) / (4 * π))) - 1)
                =O[atTop ⊓ 𝓟 {r : ℕ | Odd r}] fun r : ℕ => (r : ℝ)⁻¹) ∧
            (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, τ r ≠ 0) ∧
            Tendsto (fun r : ℕ => 4 * π / r * Real.log ‖τ r‖) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
              (𝓝 (Hyperbolic.volume M).toReal) := by
  refine ⟨nonempty_completeStructure_iff hK hM,
    fun r hr h3 => ⟨_, isSO3Value_surgeryValue hK hM hr h3⟩, fun τ hτ hp => ?_⟩
  obtain ⟨α, β, h, -⟩ := exists_isSaddle hp
  have hcs := isChernSimonsInvariant_of_fill hK hM hp h fun S hS hSs F hF g F' hg hF' =>
    exists_isStripGauge_of_isSurgery hK hM hp hS hSs hF hg hF'
  exact exists_asymptotics hK hM (h.hasLatticeAsymptotic hp)
    (toReal_volume_eq_re_potential hK hM hp h) hcs τ hτ

end WRT
