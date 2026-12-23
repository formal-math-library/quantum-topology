/-
Proof of the Turaev–Viro volume conjecture for the complement of the figure-eight knot.
-/
import Canon.TuraevViro.LinkComplement.Statements
import Canon.Bridge.Proofs.TuraevViro.FigureEightIdeal
import Canon.Lemmas.StateIntegral.Volume

/-!
# The Turaev–Viro volume conjecture for the figure-eight knot complement: proof

The complement has an ideal triangulation by two tetrahedra, and the invariants of all the
triangulations of all exteriors have the same values.

* `TuraevViro.tendsto_log_invariant_figureEightComplement_proved`
-/

open scoped Manifold Real Topology

open Filter

namespace TuraevViro

/-- **Turaev–Viro volume conjecture for the figure-eight knot complement.**

Route: Theorem 4.1 is `Knot.exists_invariant_figureEight`, by Theorem 1.1 (for this knot
`Knot.Tube.invariant_figureEight`, through the double of the exterior,
`Knot.so3RTValue_figureEight_mirror_sum`), the formula of Habiro and Le for the coloured Jones
values (`Canon.FigureEight.coloredJones_eq`) and the growth of the sum over the colours
(`VolumeConjecture.tendsto_log_sum_sq_figureEightSum`). There the products of sines follow the
Lobachevsky function (`VolumeConjecture.abs_log_abs_figureEightProd_sub_le`), which is largest at
`π/6` (`Hyperbolic.abs_lobachevsky_le_pi_div_six`) and takes the value `3/2 Λ(π/3)` there
(`Hyperbolic.lobachevsky_pi_div_six`). The ideal triangulation is the one by two tetrahedra:
truncated, it is the orbit space of Riley's group without the orbits of depth below `1/100`
(`Canon.UpperHalfSpace3.FigureEight.nonempty_homeomorph_deepCore`), and that is an exterior because
the rest is a product inside a solid torus about the knot
(`Knot.Tube.exists_isIdeal_exterior_figureEight`). The volume `2 v₃` is
`Knot.isHyperbolic_and_volume_figureEight`, and its decimals are
`Hyperbolic.figureEightVolume_zero_bounds`. -/
theorem tendsto_log_invariant_figureEightComplement_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    K.IsHyperbolic ∧
      |(Hyperbolic.volume ↥K.complement).toReal - 2.02988| < 0.00001 ∧
      (∃ X, K.IsCompactComplement X ∧ ∃ T : GluedTetrahedra ↥X, T.IsIdeal) ∧
      ∃ v : ℕ → ℝ,
        (∀ X, K.IsCompactComplement X → ∀ T : GluedTetrahedra ↥X, T.IsIdeal →
          ∀ r : ℕ, Odd r → 3 ≤ r →
            T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) =
              (v r : ℂ)) ∧
        (∀ r : ℕ, Odd r → 3 ≤ r → 0 < v r) ∧
        Tendsto (fun r : ℕ => 2 * π / r * Real.log (v r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
          (𝓝 (Hyperbolic.volume ↥K.complement).toReal) := by
  obtain ⟨hhyp, hvol⟩ := Knot.isHyperbolic_and_volume_figureEight hK
  obtain ⟨T₁, -, -, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K
    isOpen_univ (Set.subset_univ _)
  obtain ⟨v, hv, hpos, hlim⟩ := Knot.exists_invariant_figureEight hK
  have hreal : (Hyperbolic.volume ↥K.complement).toReal = Hyperbolic.figureEightVolume 0 := by
    have hb := Hyperbolic.three_mul_lobachevsky_pi_div_three_bounds.1
    rw [hvol, Hyperbolic.v3,
      show Hyperbolic.UpperHalfSpace.hyperbolicVolume Hyperbolic.v3.regularIdealTetrahedron =
        ENNReal.ofReal (3 * Hyperbolic.lobachevsky (π / 3)) from
        Hyperbolic.TetrahedronAux.volume_tetrahedron,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by linarith),
      Hyperbolic.figureEightVolume_zero]
    ring
  obtain ⟨hlo, hhi⟩ := Hyperbolic.figureEightVolume_zero_bounds
  refine ⟨hhyp, ?_, ⟨T₁.exterior, ⟨T₁, rfl⟩, T₁.exists_isIdeal_exterior_figureEight hK⟩, v, ?_,
    hpos, hlim⟩
  · rw [hreal, abs_lt]
    norm_num at hlo hhi ⊢
    constructor <;> linarith
  · rintro X ⟨T', rfl⟩ T - r hr hr3
    exact hv T' (Homeomorph.refl _) T r hr hr3

end TuraevViro
