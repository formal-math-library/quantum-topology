/-
Proof of the Turaev–Viro volume conjecture for the exterior of the figure-eight knot.
-/
import Canon.TuraevViro.FigureEightGrowth.Statements
import Canon.Bridge.Proofs.TuraevViro.FigureEightExterior
import Canon.Lemmas.Knot.ExteriorOrientable

/-!
# The Turaev–Viro volume conjecture for the figure-eight knot exterior: proof

The invariants are squared coloured Jones values summed over the colours, and their growth is that
of the largest of them.

* `TuraevViro.tendsto_log_invariant_figureEight_proved`
-/

open scoped Manifold Real Topology

open Filter

namespace TuraevViro

/-- **Turaev–Viro volume conjecture for the figure-eight knot.**

Route: Theorem 4.1 by Theorem 1.1, `Knot.Tube.invariant_figureEight`. Theorem 2.9 is
`TuraevViro.GluedTetrahedra.turaevViro_eq_card_mul_turaevViroSO3`, with the count of the colourings
of level three in `Knot.Tube.invariant_eq_turaevViroSO3`; Theorem 3.1 is
`Knot.exists_stateSum_figureEight_eq_so3RTValue`. Departure: the TQFT pairing in the proof of
Theorem 1.1 is replaced by the surgery presentation of the double by the sum with the mirror
image, evaluated in `Knot.so3RTValue_figureEight_mirror_sum`, where the coloured Jones values are
given by the formula of Habiro and Le, `Canon.FigureEight.coloredJones_eq`. The growth of the sum is
`VolumeConjecture.tendsto_log_sum_sq_figureEightSum`, with the maximum of the Lobachevsky function
at `π/6` (`Hyperbolic.abs_lobachevsky_le_pi_div_six`), which is
`Hyperbolic.lobachevsky_pi_div_six`. The volume `2 v₃` of the complement is
`Knot.isHyperbolic_and_volume_figureEight`; the exteriors are bounded by one torus and
orientable by `Knot.Link.IsCompactComplement.isOrientableTorusBounded`. -/
theorem tendsto_log_invariant_figureEight_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    K.IsHyperbolic ∧
      Hyperbolic.volume ↥K.complement = ENNReal.ofReal (2 * Hyperbolic.v3) ∧
      (∀ X, K.IsCompactComplement X →
        IsCompact X ∧ TopManifold.IsTopologicalManifold 3 ↥X ∧
          Nonempty (TopManifold.Orientation 3 ↥X) ∧
          Nonempty (↥(TopManifold.boundary 3 ↥X) ≃ₜ Circle × Circle)) ∧
      (∃ X, K.IsCompactComplement X ∧ Nonempty (GluedTetrahedra ↥X)) ∧
      ∃ v : ℕ → ℝ,
        (∀ X, K.IsCompactComplement X → ∀ (T : GluedTetrahedra ↥X) (r : ℕ), Odd r → 3 ≤ r →
          T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) =
            (v r : ℂ)) ∧
        (∀ r : ℕ, Odd r → 3 ≤ r → 0 < v r) ∧
        Tendsto (fun r : ℕ => 2 * π / r * Real.log (v r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
          (𝓝 (Hyperbolic.volume ↥K.complement).toReal) := by
  obtain ⟨hhyp, hvol⟩ := Knot.isHyperbolic_and_volume_figureEight hK
  obtain ⟨T₁, -, -, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K
    isOpen_univ (Set.subset_univ _)
  obtain ⟨v, hv, hpos, hlim⟩ := Knot.exists_invariant_figureEight hK
  refine ⟨hhyp, hvol, fun _ hX => hX.isOrientableTorusBounded,
    ⟨T₁.exterior, ⟨T₁, rfl⟩, T₁.nonempty_gluedTetrahedra_figureEight hK⟩, v, ?_, hpos, hlim⟩
  rintro X ⟨T', rfl⟩ T r hr hr3
  exact hv T' (Homeomorph.refl _) T r hr hr3

end TuraevViro
