import Canon.WKnot.Exponential
import Canon.RingTheory.PowerSeries.ExpExpansion
import Canon.RingTheory.GradedCompletionExp
import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# The expansion of long w-knots and the Alexander polynomial: statement
-/

namespace WKnot

open ArrowSpace ArrowSpace.Completion LongGaussDiagram

/-- **The universal finite type invariant of w-knots is the Alexander polynomial**
(Bar-Natan–Dancso, Theorem 3.26 with formula (22)). In the graded completion of the algebra
of arrow diagrams modulo 6T, TC and RI:

* the wheel with one spoke vanishes;
* the completion is the algebra of formal power series in the single arrow and the wheels
  with at least two spokes: there is an isomorphism of algebras from the power series in
  variables `X 0, X 1, X 2, …` sending `X 0` to the arrow and `X (k + 1)` to the wheel with
  `k + 2` spokes, which respects degrees, the arrow having degree one and the wheel with `k`
  spokes degree `k`;
* for every diagram `K` of a long w-knot and each representative `t ^ n * A(K)` of its
  Alexander polynomial, the value of the representative at `e ^ x` is a power series with
  constant coefficient `1`, and the expansion of `K` is the exponential of the self-linking
  number times the arrow, minus the formal logarithm of that power series in which every
  power `x ^ k` is replaced by the wheel with `k` spokes; the logarithm is the one of the
  ring of rational power series, which is the graded completion of `ℚ` along the powers of
  the unit ideal, so that the power series is named there as an element `g`;
* two diagrams have the same expansion exactly when they have the same self-linking number
  and their Alexander polynomials differ by a power of `t`;
* the expansions of two diagrams agree modulo the arrow exactly when their Alexander
  polynomials differ by a power of `t`;
* the quotient `𝒜ʳᵉᵈᵘᶜᵉᵈ` of the completion by the relations `D_A = 0` and
  `w_k w_l = w_{k + l}` is identified with the space of power series in `x` without linear
  term, the series `∑ c_k x ^ k` being the class of `∑ c_k w_k`; the value at
  `e ^ x` of the Alexander polynomial of a diagram `K` has no linear term, and in
  `𝒜ʳᵉᵈᵘᶜᵉᵈ` the expansion of `K` is its inverse (formula (23)).

Catalogue: qt-thm-universal-invariant-of-w-knots-is-the-alexander-polynomial
First proved or stated (we believe): Bar-Natan, Dancso (2014), Finite type invariants of w-knotted objects I. -/
theorem expansion_eq_exp_selfLinking_sub_log_alexander :
    wheel 1 = 0 ∧
    (∃ Φ : MvPowerSeries ℕ ℚ ≃ₐ[ℚ] Completion,
      Φ (MvPowerSeries.X 0) = arrow ∧ (∀ k : ℕ, Φ (MvPowerSeries.X (k + 1)) = wheel (k + 2)) ∧
        ∀ (f : MvPowerSeries ℕ ℚ) (m : ℕ),
          (∀ d : ℕ →₀ ℕ, Finsupp.weight (fun i : ℕ => if i = 0 then 1 else i + 1) d = m →
            MvPowerSeries.coeff d f = 0) → Φ f m = 0) ∧
    (∀ K : LongGaussDiagram,
      (∀ n : ℤ,
        PowerSeries.constantCoeff
          (LaurentPolynomial.expSubstB (LaurentPolynomial.T n * K.alexander)) = 1 ∧
        ∃ g : GradedCompletion fun i : ℕ => (⊤ : Submodule ℚ ℚ) ^ i,
          (g : PowerSeries ℚ) =
            LaurentPolynomial.expSubstB (LaurentPolynomial.T n * K.alexander) ∧
          K.expansion = exp fun m => K.selfLinking • arrow m -
            PowerSeries.coeff m (GradedCompletion.log g : PowerSeries ℚ) • wheel m m) ∧
      ∀ K' : LongGaussDiagram,
        (K.expansion = K'.expansion ↔
          K.selfLinking = K'.selfLinking ∧
            ∃ n : ℤ, K'.alexander = LaurentPolynomial.T n * K.alexander) ∧
        ((∃ u : Completion, K.expansion - K'.expansion = arrow * u) ↔
          ∃ n : ℤ, K'.alexander = LaurentPolynomial.T n * K.alexander)) ∧
    ∃ e : Reduced ≃ₗ[ℚ] LinearMap.ker (PowerSeries.coeff (R := ℚ) 1),
      (∀ f : LinearMap.ker (PowerSeries.coeff (R := ℚ) 1),
        e (Reduced.mk fun m => PowerSeries.coeff m (f : PowerSeries ℚ) • wheel m m) = f) ∧
      ∀ K : LongGaussDiagram,
        PowerSeries.coeff 1 (LaurentPolynomial.expSubstB K.alexander) = 0 ∧
        (e (Reduced.mk K.expansion) : PowerSeries ℚ) *
          LaurentPolynomial.expSubstB K.alexander = 1 :=
  sorry

end WKnot
