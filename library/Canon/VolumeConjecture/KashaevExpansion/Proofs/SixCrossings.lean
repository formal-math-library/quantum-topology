/-
Proof of the expansion of the Kashaev invariants of the knots with six crossings.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixOne.Assembly
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Assembly
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Assembly
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.TableCases
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Table
import Canon.VolumeConjecture.KashaevExpansion.Statements

/-!
# The expansion of Ohtsuki and Yokota for the knots with six crossings

## Main results

* `VolumeConjecture.ohtsukiYokota_sixCrossings_proved`
-/

noncomputable section

open scoped Manifold ContDiff Real

open Filter Asymptotics VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord

namespace VolumeConjecture

attribute [local instance 0] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 TopCat.of.chartedSpace

/-- **The expansion of Ohtsuki and Yokota for the knots with six crossings.**

Route: that of Ohtsuki and Yokota.  For a word of each of `6₁`, `6₂`, `6₃` the invariant is a finite
sum, from Kashaev's R-matrix (`Expansion.kashaevValue_eq_conj_openSum`) or, for `6₁`, from the
coloured Jones polynomial (`Expansion.SixOne.kashaevValue_of_isClosure`); the quantum dilogarithm
is expanded (`Expansion.exists_norm_qdilog_sub_sum_le`), the saddle point method gives all orders
(`Expansion.SixOne.exists_expansion_kashaevSum`, `Expansion.DilogData.exists_hasExpansion`), and
the critical value is the complex volume
(`Expansion.SmallKnots.isHyperbolic_and_hasKashaevExpansion_of_certificates`).
Departures: the sum becomes the integral by moving contours
(`Expansion.norm_sum_sub_integral_le`), not by Poisson summation; the critical value is not read
off a potential of the gluing equations but matched with the flattened Rogers values of a
certified ideal triangulation of the complement; the table of knots is proved by a checked list
of Gauss codes (`Expansion.exists_isClosureKnot_six`), and mirror image and direction follow by
symmetry (`Expansion.hasKashaevExpansion_mirror`, `Expansion.hasKashaevExpansion_reverse`). -/
theorem ohtsukiYokota_sixCrossings_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (h₀ : K₀.toSphere.IsotopicB K)
    (h6 : Knot.crossingNumber K₀ = 6) (hprime : K.IsPrime)
    (oU : Manifold.Orientation (𝓡 3) ↥K.complement)
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val) :
    K.IsHyperbolic ∧
      ∃ (ς : ℂ) (c : ℝ) (w : ℂ) (κ : ℕ → ℂ), w ≠ 0 ∧ Hyperbolic.IsChernSimonsInvariant oU c ∧
        2 * π * ς = (Hyperbolic.volume ↥K.complement).toReal + Complex.I * c ∧
        ∀ d : ℕ, 1 ≤ d →
          (fun N : ℕ =>
              LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                  (Units.mk0 (Complex.exp (-(2 * π * Complex.I) / N / 4)) (Complex.exp_ne_zero _))
                  (ColoredJones.ofLink K N) /
                (Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w) -
              (1 + ∑ i ∈ Finset.Icc 1 d, κ i * (2 * π * Complex.I / N) ^ i))
            =O[atTop] fun N : ℕ => (2 * π * Complex.I / N) ^ (d + 1) := by
  suffices h : K.IsHyperbolic ∧ HasKashaevExpansion K oU from ⟨h.1, h.2.six_form⟩
  obtain ⟨x, hx, hxK⟩ := exists_isClosureKnot_six h₀ h6 hprime
  simp only [tableBraidsSix, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SixOne.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSix[0]) (ms := [])
      (by decide +kernel) (.inl rfl) (by decide +kernel) hxK hU
  · exact isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SixOne.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSix[1]) (ms := [])
      (by decide +kernel) (.inl rfl) (by decide +kernel) hxK hU
  · exact isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SixTwo.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSix[2]) (ms := [])
      (by decide +kernel) (.inl rfl) (by decide +kernel) hxK hU
  · exact isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SixTwo.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSix[3]) (ms := [])
      (by decide +kernel) (.inl rfl) (by decide +kernel) hxK hU
  · exact isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SixThree.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSix[4]) (ms := [])
      (by decide +kernel) (.inl rfl) (by decide +kernel) hxK hU
  · exact isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SixThree.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSix[5]) (ms := [])
      (by decide +kernel) (.inl rfl) (by decide +kernel) hxK hU

end VolumeConjecture

end
