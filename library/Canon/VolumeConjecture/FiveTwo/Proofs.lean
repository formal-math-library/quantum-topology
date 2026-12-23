import Canon.VolumeConjecture.FiveTwo.Statements
import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.Bridge.Proofs.Knot.SmallTwistKnots
import Canon.Bridge.Proofs.KnotPolynomial.Kashaev
import Canon.Other.Proofs.KnotPolynomial.VolumeConjecture.Proofs.FiveTwo
import Canon.VolumeConjecture.KashaevExpansion.Proofs.FiveTwo.Complement

/-!
# The volume conjecture for the knot `5₂`: proof

A knot `5₂` of the 3-sphere is the image of a knot of space that is `5₂` in period one; the
hyperbolic volume of its complement and the growth of the invariants of its braid words are known
there, and both are carried back to the knot of the sphere.
-/

open scoped Manifold
open Filter

namespace VolumeConjecture

/-- The volume conjecture for the knot `5₂`: it is hyperbolic, its Kashaev invariants are nonzero
for large `N`, and `2π log |⟨K⟩_N| / N` tends to the volume of the complement.

Route: the source only reports the result, as due to Kashaev and Yokota; the proof is the saddle
point method as made rigorous by Ohtsuki, for a knot of space with a diagram of `5₂`.  The invariant
is a double sum of `q`-factorials (`Canon.FiveTwo.reducedColoredJonesValue_word`), which the quantum
dilogarithm interpolates (`Canon.QuantumDilog.prod_one_sub_eq`,
`Canon.QuantumDilog.norm_qdilog_sub_le`).  The potential has a critical point
(`Canon.FiveTwo.exists_saddle`) that dominates (`Canon.FiveTwo.re_potential_saddle_plane_le`), and
the integral through it grows as its value there says
(`Canon.FiveTwo.exists_tendsto_rectangleIntegral`); for the braid words of the knot this is
`Canon.FiveTwo.eventually_ne_zero_and_tendsto_log_kashaevInvariant`.  The critical value is the
volume of the complement, three ideal tetrahedra
(`VolumeConjecture.Expansion.FiveTwo.nonempty_compl_homeomorph_gluing`,
`Canon.FiveTwo.IsSaddle.hasHyperbolicVolume_gluing`). Departures: the sum becomes an integral by
moving contours (`Canon.FiveTwo.eventually_norm_sum_sub_integral_le`), not by Poisson summation; the
hyperbolic structure is built explicitly. The knot of the 3-sphere is isotopic to the image of such a
knot (`Knot.IsFiveTwo.exists_isotopicB_toSphere`), which carries over the invariants
(`Kashaev.ofLink_eq_kashaevInvariant`), hyperbolicity and volume
(`Knot.Link.isHyperbolic_and_volume_of_toPeriodOne`). -/
theorem volumeConjecture_fiveTwo_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsFiveTwo K) :
    K.IsHyperbolic ∧
      (∀ᶠ N : ℕ in Filter.atTop, Kashaev.ofLink K N ≠ 0) ∧
      Filter.Tendsto
        (fun N : ℕ => 2 * Real.pi * Real.log ‖Kashaev.ofLink K N‖ / N)
        Filter.atTop (nhds (Hyperbolic.volume ↥K.complement).toReal) := by
  obtain ⟨K₀, hiso, hK₀⟩ := hK.exists_isotopicB_toSphere
  obtain ⟨t₀, u₀, hs⟩ := Canon.FiveTwo.exists_saddle
  obtain ⟨e⟩ := VolumeConjecture.Expansion.FiveTwo.nonempty_compl_homeomorph_gluing hK₀
    (Complex.exp (-(Real.pi * Complex.I * t₀)))
  obtain ⟨hhyp, hvol⟩ := Knot.Link.isHyperbolic_and_volume_of_toPeriodOne hiso
    (hs.hasHyperbolicVolume_gluing.congr e.symm)
  obtain ⟨m, w, h⟩ := ColoredJones.exists_isClosure_mk K₀
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 :=
    ⟨m - 1, by have := ColoredJones.one_le_of_isClosure h; omega⟩
  obtain ⟨h₀, hlim⟩ := Canon.FiveTwo.eventually_ne_zero_and_tendsto_log_kashaevInvariant hs hK₀
    h.closureDiagram_represents
  have he : ∀ N : ℕ, Kashaev.ofLink K N = Canon.BraidWord.kashaevInvariant (n := n) w N :=
    Kashaev.ofLink_eq_kashaevInvariant hiso h.closureDiagram_represents
  simp only [he, hvol, ENNReal.toReal_ofReal hs.hasHyperbolicVolume_gluing.1]
  exact ⟨hhyp, h₀, hlim⟩

end VolumeConjecture
