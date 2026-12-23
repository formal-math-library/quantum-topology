/-
Proof of the expansion of the Kashaev invariants of the hyperbolic knots with seven crossings.
-/
import Canon.VolumeConjecture.KashaevExpansion.Statements
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Assembly
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Assembly
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Assembly
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Assembly
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Assembly
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Assembly
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.TableCases
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Table

/-!
# Ohtsuki's expansion for the hyperbolic knots with seven crossings

## Main results

* `VolumeConjecture.ohtsuki_sevenCrossings_proved`
-/

noncomputable section

open scoped Manifold ContDiff Real

open Filter Asymptotics VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord

namespace VolumeConjecture

attribute [local instance 0] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 TopCat.of.chartedSpace

/-- **Ohtsuki's expansion for the hyperbolic knots with seven crossings.**

Route: Ohtsuki's.  For a word of each of `7₂`, …, `7₇` the invariant is a finite sum from
the R-matrix, in Kashaev's form (`Expansion.kashaevValue_eq_conj_openSum`) or, for `7₂`, `7₃`,
`7₄`, in that of the coloured Jones polynomial (`Expansion.eval₂_ofLink_eq_stateSum`); the quantum
dilogarithm is expanded (`Expansion.exists_norm_qdilog_sub_sum_le`), the saddle point method gives
all orders (`Expansion.DilogData.exists_hasExpansion`; for `7₂`, with the summands continued
across facets, `Expansion.DilogData.exists_hasExpansion_continuation`), and the critical value is
the complex volume (`Expansion.SmallKnots.isHyperbolic_and_hasKashaevExpansion_of_certificates`).
Departures: the sum becomes the integral by moving contours
(`Expansion.norm_sum_sub_integral_le`), not by Poisson summation; the sums are reduced by
q-binomial identities to forms with fewer indices; the critical value is not read off a potential
of the gluing equations but matched with the flattened Rogers values of a certified ideal
triangulation of the complement; the table of knots is proved by a checked list of Gauss codes
(`Expansion.exists_isClosureKnot_seven`), and mirror image and direction follow by symmetry
(`Expansion.hasKashaevExpansion_mirror`, `Expansion.hasKashaevExpansion_reverse`). -/
theorem ohtsuki_sevenCrossings_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (h₀ : K₀.toSphere.IsotopicB K)
    (h7 : Knot.crossingNumber K₀ = 7) (hhyp : K.IsHyperbolic)
    (oU : Manifold.Orientation (𝓡 3) ↥K.complement)
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val) :
    ∃ (ς : ℂ) (c : ℝ) (w : ℂ) (κ : ℕ → ℂ), w ≠ 0 ∧ Hyperbolic.IsChernSimonsInvariant oU c ∧
      2 * π * ς = (Hyperbolic.volume ↥K.complement).toReal + Complex.I * c ∧
      ς.re = (Hyperbolic.volume ↥K.complement).toReal / (2 * π) ∧
      ∀ d : ℕ, 1 ≤ d →
        (fun N : ℕ =>
            LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                (Units.mk0 (Complex.exp (-(2 * π * Complex.I) / N / 4)) (Complex.exp_ne_zero _))
                (ColoredJones.ofLink K N) -
            Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w *
              (1 + ∑ i ∈ Finset.Icc 1 d, κ i * (2 * π * Complex.I / N) ^ i))
          =O[atTop] fun N : ℕ =>
            ‖Complex.exp (N * ς)‖ * (N : ℝ) ^ (3 / 2 : ℝ) * ((N : ℝ) ^ (d + 1))⁻¹ := by
  suffices h : K.IsHyperbolic ∧ HasKashaevExpansion K oU from h.2.seven_form
  obtain ⟨x, hx, hxK⟩ := exists_isClosureKnot_seven h₀ h7 hhyp
  simp only [tableBraidsSeven, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenTwo.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[0]) (ms := [])
      (by decide +kernel) (.inl rfl) (by decide +kernel) hxK hU
  · exact isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenTwo.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[1]) (ms := [])
      (by decide +kernel) (.inl rfl) (by decide +kernel) hxK hU
  · exact isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenThree.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[2]) (ms := [])
      (by decide +kernel) (.inl rfl) (by decide +kernel) hxK hU
  · exact isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenThree.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[3]) (ms := [])
      (by decide +kernel) (.inl rfl) (by decide +kernel) hxK hU
  · exact isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenFour.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[4]) (ms := [])
      (by decide +kernel) (.inl rfl) (by decide +kernel) hxK hU
  · exact isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenFour.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[5]) (ms := [])
      (by decide +kernel) (.inl rfl) (by decide +kernel) hxK hU
  · exact isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenFive.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[6]) (ms := [])
      (by decide +kernel) (.inl rfl) (by decide +kernel) hxK hU
  · exact isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenFive.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[7]) (ms := [])
      (by decide +kernel) (.inl rfl) (by decide +kernel) hxK hU
  · exact isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenSix.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[8]) (ms := [])
      (by decide +kernel) (.inl rfl) (by decide +kernel) hxK hU
  · exact isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenSix.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[9]) (ms := [])
      (by decide +kernel) (.inl rfl) (by decide +kernel) hxK hU
  · exact isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenSeven.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[10]) (ms := [])
      (by decide +kernel) (.inl rfl) (by decide +kernel) hxK hU
  · exact isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenSeven.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[11]) (ms := [])
      (by decide +kernel) (.inl rfl) (by decide +kernel) hxK hU

end VolumeConjecture

end
