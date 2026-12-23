import Canon.ColoredJones.KashaevConjecture
import Canon.VolumeConjecture.HyperbolicKnots.Statements
import Canon.VolumeConjecture.Proofs.SmallCrossings

/-!
# Known cases of Kashaev's volume conjecture

The conclusion of `VolumeConjecture.kashaevVolumeConjecture` is proved for the hyperbolic knots with
at most seven crossings.  The conjecture is about every hyperbolic knot and stays open.

## Main results

* `KashaevVolumeConjecture.conclusion_of_holdsFor`: for a hyperbolic knot, the printed form of the
  general volume conjecture gives Kashaev's.
* `KashaevVolumeConjecture.conclusion_of_crossingNumber_le_seven`: the known cases.
* `KashaevVolumeConjecture.kashaevConjectureFor_iff`: the form with coloured Jones polynomials says
  the same.
-/

open scoped Manifold Real
open Filter Topology
open ConjectureProofs.VolumeConjecture

namespace KashaevVolumeConjecture

/-- For a hyperbolic knot the printed form of the general volume conjecture gives Kashaev's. -/
theorem conclusion_of_holdsFor {K : SphereKnot} (hK : K.IsHyperbolic) (h : HoldsFor K) :
    (∀ᶠ N : ℕ in atTop, Kashaev.ofLink K N ≠ 0) ∧
      Tendsto (fun N : ℕ => 2 * π * Real.log ‖Kashaev.ofLink K N‖ / N)
        atTop (𝓝 (Hyperbolic.volume ↥K.complement).toReal) := by
  obtain ⟨h0, L, hlim, hvol, hjsj⟩ := h
  have hL := congrArg EReal.toReal hvol
  rw [EReal.toReal_coe, EReal.toReal_coe_ennreal, hjsj hK] at hL
  refine ⟨?_, ?_⟩
  · filter_upwards [h0, eventually_value_one K] with N hN he
    rwa [he, value_one]
  · rw [← hL]
    refine (hlim.const_mul (2 * π)).congr' ?_
    filter_upwards [eventually_value_one K] with N he
    rw [he, value_one]
    ring

/-- Kashaev's volume conjecture holds for the hyperbolic knots with at most seven crossings. -/
theorem conclusion_of_crossingNumber_le_seven {K : SphereKnot}
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h₀ : K₀.toSphere.IsotopicB K)
    (h7 : Knot.crossingNumber K₀ ≤ 7) (hK : K.IsHyperbolic) :
    (∀ᶠ N : ℕ in atTop, Kashaev.ofLink K N ≠ 0) ∧
      Tendsto (fun N : ℕ => 2 * π * Real.log ‖Kashaev.ofLink K N‖ / N)
        atTop (𝓝 (Hyperbolic.volume ↥K.complement).toReal) :=
  conclusion_of_holdsFor hK
    (FurtherProofs.VolumeConjecture.holdsFor_of_crossingNumber_le_seven h₀ h7 hK)

/-- The limit in terms of coloured Jones polynomials is the limit in terms of Kashaev's invariants,
by the theorem of Murakami and Murakami. -/
theorem kashaevConjectureFor_iff (K : SphereKnot) :
    ColoredJones.KashaevConjectureFor K ↔
      Tendsto (fun N : ℕ => 2 * π * Real.log ‖Kashaev.ofLink K N‖ / N)
        atTop (𝓝 (Hyperbolic.volume ↥K.complement).toReal) := by
  refine tendsto_congr' ?_
  filter_upwards [eventually_value_one K] with N he
  rw [he, value_one, ColoredJones.kashaevTerm]

end KashaevVolumeConjecture
