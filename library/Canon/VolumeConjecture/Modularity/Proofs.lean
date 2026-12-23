/-
Proof of the theorem of Bettin and Drappeau.
-/
import Canon.VolumeConjecture.Modularity.Statements
import Canon.VolumeConjecture.Modularity.Proofs.SmallKnots

/-!
# The Kashaev invariant of small knots is modular

The knots of at most seven crossings are `4₁` and the nine other knots of the table without `7₂`.
For `4₁` all summands are positive; each of the nine sums of q-Pochhammer symbols has an expansion
at every cusp, and neither the sum nor its leading twist vanishes, by checks modulo primes below a
level and by an estimate from there on.

## Main results

* `VolumeConjecture.bettinDrappeau_modularity_proved`.
-/

open scoped Manifold Real MatrixGroups

open Filter Asymptotics

noncomputable section

namespace VolumeConjecture

open ModularityAux

-- the instances that the statement finds
attribute [local instance 0] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 TopCat.of.chartedSpace

/-- **Bettin–Drappeau modularity theorem.** The statement `bettinDrappeau_modularity`.

Route: `ModularityAux.qPochhammer_mul_exp_progressionDilog` and
`ModularityAux.exists_norm_progressionDilog_sub_sum_le` (the reciprocity formula and its error
terms), `ModularityAux.sumAt_cusp` (the sum split into classes and boxes),
`Expansion.exists_affine_lattice_expansion_of_bound` (Poisson summation and the saddle-point
method), `ModularityAux.hasCuspExpansion_sumAt` (the expansion at a cusp),
`ModularityAux.hasNonvanishingExpansion_of_point` with `ModularityAux.saddleBounds_of_certificate`
(Ohtsuki's and Ohtsuki–Yokota's potentials, bounded off the saddle region by certificates),
`ModularityAux.hasModularValues_of_mem_modularTable` (their formulas of the Kashaev invariants),
`ModularityAux.hasKashaevExpansion_of_isClosureKnot` and `ModularityAux.exp_rate_eq` (the complex
volume), `ModularityAux.exists_modularity_of_table` (the table of knots),
`ModularityAux.FigureEight.exists_modularity` (`4₁`, by positive summands).  Departures: the
reciprocity comes from dilogarithms of progressions and not from the formula of Abel and Plana; the
non-vanishing of the sum at every root of unity and of the leading twist at every cusp is proved
(`ModularityAux.forall_sumAt_ne_zero`, `ModularityAux.forall_cuspTwist_ne_zero`): by Galois
conjugation it is enough to exclude zeros at one root of each level, which is done modulo primes
below a level and by `ModularityAux.RegionNumbers.nonvanishing_of_certificates` from there on. -/
theorem bettinDrappeau_modularity_proved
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
      V.im = (Hyperbolic.volume ↥K.complement).toReal ∧ (∀ α, φ α ≠ 0) ∧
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
  obtain ⟨V, c, φ, hc, hV, him, hφ, h⟩ :=
    exists_modularity_of_crossingNumber_le_seven K K₀ h₀ h7 hK h72 oU hU J hJ
  exact ⟨V, c, φ, hc, hV, him, fun α h0 => hφ α (congrFun h0 0), h⟩

end VolumeConjecture

end
