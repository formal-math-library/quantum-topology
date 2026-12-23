import Canon.Bridge.Proofs.Knot.SmallTwistKnots
import Canon.Other.Proofs.Knot.Diagram.Drawing
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Representation
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Values

/-!
# The diagram and the values of the knot `5₂`

A knot `5₂` of the sphere has a representative in space whose closed word
`σ₁ σ₂ σ₁⁻¹ σ₂ σ₁ σ₁`, or the mirror image of that diagram, is the projection of it or of its
reverse up to isotopy. The values of its coloured Jones polynomials at `T = exp (-2πi/(4N))` are
Kashaev's double sum or its conjugate, up to a factor `exp (∓2πi/N)`.

## Main results

* `VolumeConjecture.Expansion.FiveTwo.exists_representative`
* `VolumeConjecture.Expansion.FiveTwo.eval₂_ofLink_word`
* `VolumeConjecture.Expansion.FiveTwo.eval₂_ofLink_mirror`
-/

open scoped Manifold Real

open Complex LaurentPolynomial

open Canon.FiveTwo (word kashaevSum)

namespace VolumeConjecture.Expansion.FiveTwo

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A knot `5₂` has a representative in space of which, or of whose reverse, the closed word or its
mirror image is a diagram. -/
theorem exists_representative (hK : Knot.IsFiveTwo K) :
    ∃ (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (D : Canon.LinkDiagram),
      K₀.toSphere.IsotopicB K ∧ (D = word.closureDiagram ∨ D = word.closureDiagram.mirror) ∧
      (D.Represents K₀.toPeriodOne ∨ D.Represents K₀.toPeriodOne.reverse) := by
  obtain ⟨K₀, hiso, h5⟩ := hK.exists_isotopicB_toSphere
  refine ⟨K₀, ?_⟩
  obtain ⟨L, hL, hw⟩ := Canon.FiveTwo.exists_represents_word h5
  rcases hL with rfl | rfl | rfl | rfl
  · exact ⟨_, hiso, .inl rfl, .inl hw⟩
  · exact ⟨_, hiso, .inl rfl, .inr hw⟩
  all_goals have h := hw.mirror; rw [Canon.Link.mirror_mirror] at h
  · exact ⟨_, hiso, .inr rfl, .inl h⟩
  · exact ⟨_, hiso, .inr rfl, .inr h⟩

variable {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {N : ℕ}

/-- When the closed word is a diagram of the knot or of its reverse, the value is
`exp (-2πi/N)` times Kashaev's sum. -/
theorem eval₂_ofLink_word (hK : K₀.toSphere.IsotopicB K)
    (hD : word.closureDiagram.Represents K₀.toPeriodOne ∨
      word.closureDiagram.Represents K₀.toPeriodOne.reverse) (hN : 1 ≤ N) :
    eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (exp (-(2 * π * I) / N / 4)) (exp_ne_zero _)) (ColoredJones.ofLink K N) =
      (Canon.QuantumDilog.root N)⁻¹ * kashaevSum N := by
  have : NeZero N := ⟨by omega⟩
  rw [eval₂_ofLink_eq_conj hK hD hN, Canon.FiveTwo.reducedColoredJonesValue_word, map_mul,
    conj_conj, Canon.QuantumDilog.root, ← exp_conj, ← exp_neg]
  simp [neg_div, map_ofNat]

/-- When the mirror image of the closed word is a diagram of the knot or of its reverse, the value
is `exp (2πi/N)` times the conjugate of Kashaev's sum. -/
theorem eval₂_ofLink_mirror (hK : K₀.toSphere.IsotopicB K)
    (hD : word.closureDiagram.mirror.Represents K₀.toPeriodOne ∨
      word.closureDiagram.mirror.Represents K₀.toPeriodOne.reverse) (hN : 1 ≤ N) :
    eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (exp (-(2 * π * I) / N / 4)) (exp_ne_zero _)) (ColoredJones.ofLink K N) =
      Canon.QuantumDilog.root N * starRingEnd ℂ (kashaevSum N) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨L, hL⟩ := word.exists_represents_closureDiagram (by norm_num)
  have hk' : word.closureDiagram.mirror.IsKnotDiagram :=
    hD.elim (fun h => h.isKnotDiagram_iff.2 rfl) fun h => h.isKnotDiagram_iff.2 rfl
  rw [eval₂_ofLink_eq_conj hK hD hN,
    reducedColoredJonesValue_mirror Canon.FiveTwo.word_isKnotDiagram hL.isPlanar hk' hN,
    conj_conj, Canon.FiveTwo.reducedColoredJonesValue_word]

end VolumeConjecture.Expansion.FiveTwo
