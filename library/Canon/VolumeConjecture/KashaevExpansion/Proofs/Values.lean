import Canon.Bridge.Proofs.KnotPolynomial.Kashaev
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Other.Proofs.Lemmas.Knot.KnotDiagramOrientation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSymmetry
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.ConnectedSumGrowth

/-!
# The values behind the expansions of Kashaev invariants

Diagrams have their reduced coloured Jones values at `θ = 2πi/N`, and the expansions are stated
for `ColoredJones.ofLink` at `T = exp (-2πi/(4N))`: the two are complex conjugate.

## Main results

* `VolumeConjecture.Expansion.eval₂_ofLink_eq_conj`
* `VolumeConjecture.Expansion.reducedColoredJonesValue_mirror`
-/

open scoped Manifold Real

open Complex LaurentPolynomial

namespace VolumeConjecture.Expansion

variable {N : ℕ}

/-- The variable at `-θ` is the conjugate of the variable at `θ = 2πi/N`. -/
theorem map_conj_variable (N : ℕ) :
    Units.map (starRingEnd ℂ : ℂ →* ℂ) (Units.mk0 (exp (2 * π * I / N / 4)) (exp_ne_zero _)) =
      Units.mk0 (exp (-(2 * π * I) / N / 4)) (exp_ne_zero _) := by
  refine Units.ext ?_
  simp [← exp_conj, map_ofNat, neg_div]

/-- The value at `T = exp (-2πi/(4N))` of the coloured Jones polynomial of a knot of the sphere is
the conjugate of the reduced coloured Jones value at `2πi/N` of a diagram of a representative in
space or of its reverse. -/
theorem eval₂_ofLink_eq_conj
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K₀.toSphere.IsotopicB K)
    {D : Canon.LinkDiagram}
    (hD : D.Represents K₀.toPeriodOne ∨ D.Represents K₀.toPeriodOne.reverse) (hN : 1 ≤ N) :
    eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (exp (-(2 * π * I) / N / 4)) (exp_ne_zero _)) (ColoredJones.ofLink K N) =
      starRingEnd ℂ (D.reducedColoredJonesValue N (2 * π * I / N)) := by
  obtain ⟨E, hE, hJ⟩ : ∃ E : Canon.LinkDiagram, E.Represents K₀.toPeriodOne ∧
      E.coloredJones N = D.coloredJones N := hD.elim (fun h => ⟨D, h, rfl⟩) fun h =>
    ⟨D.reverse, Canon.Link.reverse_reverse K₀.toPeriodOne ▸ h.reverse,
      Canon.LinkDiagram.coloredJones_reverse (D := D) _⟩
  obtain ⟨hk, hP⟩ : D.IsKnotDiagram ∧ D.IsPlanar := hD.elim
    (fun h => ⟨h.isKnotDiagram_iff.2 rfl, h.isPlanar⟩)
    fun h => ⟨h.isKnotDiagram_iff.2 rfl, h.isPlanar⟩
  obtain ⟨p, hp⟩ := Canon.LinkDiagram.bracketQInt_dvd_coloredJones hk hP hN
  have hp' := hp.trans (mul_comm _ p)
  rw [ColoredJones.eval₂_ofLink_eq_reducedColoredJonesValue hK hE (by omega) (-(2 * π * I) / N),
    Canon.LinkDiagram.reducedColoredJonesValue_eq_eval (hE.isKnotDiagram_iff.2 rfl) hN
      (hJ.trans hp'),
    Canon.LinkDiagram.reducedColoredJonesValue_eq_eval hk hN hp', ← map_conj_variable,
    ColoredJones.eval₂_conj]

/-- The mirror image of a knot diagram has the conjugate reduced coloured Jones value at
`2πi/N`. -/
theorem reducedColoredJonesValue_mirror {D : Canon.LinkDiagram} (hk : D.IsKnotDiagram)
    (hP : D.IsPlanar) (hk' : D.mirror.IsKnotDiagram) (hN : 1 ≤ N) :
    D.mirror.reducedColoredJonesValue N (2 * π * I / N) =
      starRingEnd ℂ (D.reducedColoredJonesValue N (2 * π * I / N)) := by
  obtain ⟨p, hp⟩ := Canon.LinkDiagram.bracketQInt_dvd_coloredJones hk hP hN
  have hp' := hp.trans (mul_comm _ p)
  have hinv : D.mirror.coloredJones N = invert p * Canon.bracketQInt N := by
    rw [Canon.LinkDiagram.coloredJones_mirror, hp', map_mul, Canon.invert_bracketQInt]
  have hu : (Units.mk0 (exp (2 * π * I / N / 4)) (exp_ne_zero _))⁻¹ =
      Units.map (starRingEnd ℂ : ℂ →* ℂ) (Units.mk0 (exp (2 * π * I / N / 4)) (exp_ne_zero _)) := by
    rw [map_conj_variable]
    exact Units.ext (by simp [← exp_neg, neg_div])
  rw [Canon.LinkDiagram.reducedColoredJonesValue_eq_eval hk' hN hinv,
    Canon.LinkDiagram.reducedColoredJonesValue_eq_eval hk hN hp', eval₂_invert, hu,
    ColoredJones.eval₂_conj]

end VolumeConjecture.Expansion
