/-
Statement of the all-orders expansion of the Kashaev invariants of the figure-eight knot.
-/
import Canon.Analysis.SpecialFunctions.Dilogarithm.Core
import Canon.Hyperbolic.Volume
import Canon.Kashaev.OfLink
import Canon.Knot.Complement
import Canon.Knot.FigureEight
import Canon.Knot.Sphere
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The expansion of the Kashaev invariants of the figure-eight knot: statement

Andersen and Hansen found the asymptotic expansion of the Kashaev invariant of the figure-eight
knot to all orders in `1/N`.  Its exponential rate is the hyperbolic volume of the complement
divided by `2π`, and its leading constant is `3 ^ (-1/4)`.

The knot is a smooth knot `K` in the 3-sphere that is isotopic to `Knot.figureEight.toSphere`; its
Kashaev invariant is `Kashaev.ofLink K N`, and `V` is `2 Im Li₂(exp (πi/3))`, the dilogarithm being
`Complex.dilog`.

* `VolumeConjecture.andersenHansen_figureEight`: the finite-sum formula for the invariants, the
  value `V` of the volume, and the expansion.
-/

open scoped Manifold Real

open Filter Asymptotics

namespace VolumeConjecture

/-- **Andersen–Hansen expansion of the Kashaev invariant of the figure-eight knot.** Let `K` be
the figure-eight knot in the 3-sphere, put `q = exp (2πi/N)` and `V = 2 Im Li₂(exp (πi/3))`.
For `N ≥ 2` the Kashaev invariant `⟨K⟩_N` is `∑_{n < N} (q; q)_n (q⁻¹; q⁻¹)_n`, which is also
`∑_{n < N} ∏_{k=1}^{n} |1 - q^k|²`; the complement of `K` has hyperbolic volume `V`; and there
are complex numbers `κ_i` such that, with `ħ = 2πi/N`, for every `n ≥ 1`
`⟨K⟩_N = exp (N V / 2π) N^(3/2) 3^(-1/4) (1 + ∑_{i=1}^{n} κ_i ħ^i + O(N^(-n-1)))` as `N → ∞`.

Catalogue: qt-thm-w-andersenhansen-asymptotic-expansion-of-the-kasha
Convention: K is a smooth knot in S³, the unit sphere of ℝ⁴, isotopic to the figure-eight knot of ℝ³ ⊂ S³; ⟨K⟩_N is Kashaev.ofLink K N; the O-term is that of the invariant divided by the leading factor, as N → ∞ through the natural numbers.
First proved or stated (we believe): Andersen, Hansen (2006), Asymptotics of the quantum invariants for surgeries on the figure 8 knot; Bettin, Drappeau (2019), Modularity and value distribution of quantum invariants of hyperbolic knots. -/
theorem andersenHansen_figureEight
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    (∀ N : ℕ, 2 ≤ N →
        Kashaev.ofLink K N = ∑ n ∈ Finset.range N, ∏ k ∈ Finset.Icc 1 n,
            (1 - Complex.exp (2 * π * Complex.I / N) ^ k) *
              (1 - (Complex.exp (2 * π * Complex.I / N))⁻¹ ^ k) ∧
          Kashaev.ofLink K N = ((∑ n ∈ Finset.range N, ∏ k ∈ Finset.Icc 1 n,
            ‖1 - Complex.exp (2 * π * Complex.I / N) ^ k‖ ^ 2 : ℝ) : ℂ)) ∧
      Hyperbolic.volume ↥K.complement =
        ENNReal.ofReal (2 * (Complex.dilog (Complex.exp (π * Complex.I / 3))).im) ∧
      ∃ κ : ℕ → ℂ, ∀ n : ℕ, 1 ≤ n →
        (fun N : ℕ =>
            Kashaev.ofLink K N /
              ((Real.exp (N * (2 * (Complex.dilog (Complex.exp (π * Complex.I / 3))).im / (2 * π))) *
                (N : ℝ) ^ (3 / 2 : ℝ) * (3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) -
              (1 + ∑ i ∈ Finset.Icc 1 n, κ i * (2 * π * Complex.I / N) ^ i))
          =O[atTop] fun N : ℕ => ((N : ℝ) ^ (n + 1))⁻¹ := sorry

end VolumeConjecture
