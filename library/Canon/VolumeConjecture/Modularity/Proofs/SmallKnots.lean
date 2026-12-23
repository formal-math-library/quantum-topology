/-
Modularity of the Kashaev invariant of the small knots, with leading terms.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.FiveTwo
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SevenFiveLevels
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SevenFourLevels
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SevenSevenLevels
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SevenSixLevels
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SevenThreeLevels
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SixOneLevels
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SixThreeLevels
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SixTwoLevels
import Canon.VolumeConjecture.Modularity.Proofs.HighLevels

/-!
# Modularity of the small knots with leading terms

For a hyperbolic knot of at most seven crossings other than `7_2` and its mirror image the values at
the rational numbers are modular, and the constant term of the series at every cusp is not zero.

## Main results

* `VolumeConjecture.ModularityAux.exists_modularity_of_crossingNumber_le_seven`
-/

noncomputable section

open scoped Manifold Real MatrixGroups

open Filter Asymptotics

namespace VolumeConjecture.ModularityAux

-- the instances that the statement finds
attribute [local instance 0] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 TopCat.of.chartedSpace

/-- **Modularity of the small knots**: the theorem of Bettin and Drappeau with series whose constant
terms are not zero. -/
theorem exists_modularity_of_crossingNumber_le_seven
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (h₀ : K₀.toSphere.IsotopicB K)
    (h7 : Knot.crossingNumber K₀ ≤ 7) (hK : K.IsHyperbolic)
    (h72 : ¬ (Knot.IsDoubleTwist 2 (-5) K ∨ Knot.IsDoubleTwist (-2) 5 K))
    (oU : Manifold.Orientation (𝓡 3) ↥K.complement)
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val)
    (J : ℚ → ℂ)
    (hJ : ∀ x : ℚ, J x = LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (2 * π * Complex.I * x / 4)) (Complex.exp_ne_zero _))
      (ColoredJones.ofLink K x.den)) :
    ∃ (V : ℂ) (c : ℝ) (φ : ℚ → ℕ → ℂ), Hyperbolic.IsChernSimonsInvariant oU c ∧
      V = Complex.I * ((Hyperbolic.volume ↥K.complement).toReal + Complex.I * c) ∧
      V.im = (Hyperbolic.volume ↥K.complement).toReal ∧ (∀ α, φ α 0 ≠ 0) ∧
      ∀ (γ : SL(2, ℤ)), 0 < γ 1 0 → ∀ (D m : ℕ), 1 ≤ D →
        ∃ E : ℚ → ℂ,
          (E =O[atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D}] fun x : ℚ =>
            (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1)) ^ m) ∧
          ∀ᶠ x : ℚ in atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D},
            J (((γ 0 0 : ℚ) * x + γ 0 1) / ((γ 1 0 : ℚ) * x + γ 1 1)) =
              J x * (2 * π / (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1))) ^ (3 / 2 : ℂ) *
                Complex.exp (V / ((γ 1 0 : ℂ) * (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1)))) *
                ((∑ k ∈ Finset.range m, φ ((γ 0 0 : ℚ) / γ 1 0) k *
                  (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1)) ^ k) + E x) := by
  obtain ⟨u₅, hu₅⟩ := FiveTwo.exists_isRoot
  obtain ⟨u₆, hu₆⟩ := SixOne.exists_isRoot
  obtain ⟨u₂, hu₂⟩ : ∃ u, Expansion.SixTwo.saddleData.root.IsRoot u :=
    Expansion.RootData.exists_isRoot (by decide +kernel)
  obtain ⟨u₃, hu₃⟩ := Expansion.SixThree.exists_isRoot_saddle
  obtain ⟨w₃, hw₃⟩ : ∃ u, Expansion.SevenThree.saddleData.root.IsRoot u :=
    Expansion.RootData.exists_isRoot (by decide +kernel)
  obtain ⟨u₄, hu₄⟩ := Expansion.SevenFour.exists_isRoot
  obtain ⟨w₅, hw₅⟩ := Expansion.SevenFive.exists_isRoot_saddle
  obtain ⟨w₆, hw₆⟩ := Expansion.SevenSix.exists_isRoot_saddle
  obtain ⟨w₇, hw₇⟩ := Expansion.SevenSeven.exists_isRoot_saddle
  exact exists_modularity_of_table (fun x hx K hK => hasModularValues_of_mem_modularTable
    (hasNonvanishingExpansion_fiveTwo hu₅ (FiveTwo.nonvanishingFrom hu₅))
    (hasNonvanishingExpansion_sixOne hu₆ (SixOne.nonvanishingFrom hu₆))
    (hasNonvanishingExpansion_sixTwo hu₂ (SixTwo.nonvanishingFrom hu₂))
    (hasNonvanishingExpansion_sixThree hu₃ (SixThree.nonvanishingFrom hu₃))
    (hasNonvanishingExpansion_sevenThree hw₃ (SevenThree.nonvanishingFrom hw₃))
    (hasNonvanishingExpansion_sevenFour hu₄ (SevenFour.nonvanishingFrom hu₄))
    (hasNonvanishingExpansion_sevenFive hw₅ (SevenFive.nonvanishingFrom hw₅))
    (hasNonvanishingExpansion_sevenSix hw₆ (SevenSix.nonvanishingFrom hw₆))
    (hasNonvanishingExpansion_sevenSeven hw₇ (SevenSeven.nonvanishingFrom hw₇)) hx hK)
    K K₀ h₀ h7 hK h72 oU hU J hJ

end VolumeConjecture.ModularityAux

end
