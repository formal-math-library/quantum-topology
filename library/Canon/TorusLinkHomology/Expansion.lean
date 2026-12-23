/-
The expansion of a rational function in `q`, `t`, `a` as a series in the grading variables
`Q`, `A`, `T` of Hogancamp and Mellit.
-/
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Expansion of rational functions in the grading variables `Q`, `A`, `T`

Hogancamp and Mellit record the three gradings of the Hochschild cohomology of a complex of
Soergel bimodules by formal variables `Q`, `A`, `T`, and write graded ranks in the variables
`q = Q²`, `t = T² Q⁻²`, `a = A Q⁻²`, with `(1 - q)⁻¹` standing for the sum of all powers of
`q`.  This file turns an element of `ℚ(q, t, a)`, the fraction field of `MvPolynomial (Fin 3) ℚ`
with `q`, `t`, `a` the variables `X 0`, `X 1`, `X 2`, into its family of coefficients.

The series are realised in the field of Hahn series with rational coefficients whose exponents
are triples of integers, ordered lexicographically with the exponent of `Q` first.  In that
field the inverse of `1 - Q²` is the sum of all powers of `Q²`.

## Main definitions

* `HogancampMellit.expansion`: the embedding of `ℚ(q, t, a)` into the field of Hahn series.
* `HogancampMellit.expansionCoeff`: the coefficient of `Q ^ i * A ^ j * T ^ k` in the expansion.
-/

noncomputable section

namespace HogancampMellit

open MvPolynomial

/-- The exponents of `Q`, `A`, `T` (in this order) in the three variables: `q = Q²`,
`t = Q⁻² T²` and `a = Q⁻² A`. -/
def varExponent : Fin 3 → ℤ ×ₗ ℤ ×ₗ ℤ :=
  ![toLex (2, toLex (0, 0)), toLex (-2, toLex (0, 2)), toLex (-2, toLex (1, 0))]

/-- The substitution `q = Q²`, `t = Q⁻² T²`, `a = Q⁻² A` on polynomials, with values in the
Hahn series with rational coefficients and exponents in `ℤ³`. -/
def substQAT : MvPolynomial (Fin 3) ℚ →+* HahnSeries (ℤ ×ₗ ℤ ×ₗ ℤ) ℚ :=
  eval₂Hom HahnSeries.C fun i => HahnSeries.single (varExponent i) 1

/-- The exponents of `Q`, `A`, `T` in the image of a monomial in `q`, `t`, `a`. -/
def monomialExponent (m : Fin 3 →₀ ℕ) : ℤ ×ₗ ℤ ×ₗ ℤ :=
  m 0 • varExponent 0 + m 1 • varExponent 1 + m 2 • varExponent 2

/-- Distinct monomials in `q`, `t`, `a` go to distinct monomials in `Q`, `A`, `T`. -/
theorem monomialExponent_injective : Function.Injective monomialExponent := by
  intro m m' h
  have h1 := congrArg (fun x => (ofLex x).1) h
  have h2 := congrArg (fun x => (ofLex (ofLex x).2).1) h
  have h3 := congrArg (fun x => (ofLex (ofLex x).2).2) h
  simp [monomialExponent, varExponent] at h1 h2 h3
  ext i
  fin_cases i <;> simp <;> omega

/-- The substitution sends a monomial to a monomial. -/
theorem substQAT_monomial (m : Fin 3 →₀ ℕ) (c : ℚ) :
    substQAT (monomial m c) = HahnSeries.single (monomialExponent m) c := by
  unfold substQAT
  rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_three]
  simp only [HahnSeries.single_pow, one_pow, HahnSeries.single_mul_single, mul_one,
    HahnSeries.C_apply, zero_add, monomialExponent]

/-- The coefficients of a polynomial are coefficients of its image under the substitution. -/
theorem coeff_substQAT (p : MvPolynomial (Fin 3) ℚ) (m : Fin 3 →₀ ℕ) :
    (substQAT p).coeff (monomialExponent m) = p.coeff m := by
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [substQAT_monomial, HahnSeries.coeff_sum, HahnSeries.coeff_single,
    monomialExponent_injective.eq_iff]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.mp h).symm

/-- The substitution `q = Q²`, `t = Q⁻² T²`, `a = Q⁻² A` is injective on polynomials. -/
theorem substQAT_injective : Function.Injective substQAT := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext m
  rw [← coeff_substQAT, hp]
  rfl

/-- The expansion of a rational function in `q`, `t`, `a` as a series in `Q`, `A`, `T`: the
homomorphism from `ℚ(q, t, a)` to the field of Hahn series that extends the substitution
`q = Q²`, `t = Q⁻² T²`, `a = Q⁻² A`. -/
def expansion : FractionRing (MvPolynomial (Fin 3) ℚ) →+* HahnSeries (ℤ ×ₗ ℤ ×ₗ ℤ) ℚ :=
  IsFractionRing.lift substQAT_injective

/-- The coefficient of `Q ^ i * A ^ j * T ^ k` in a graded rank that is written in the variables
`q`, `t`, `a` of Hogancamp and Mellit: the rational function `x` of `q`, `t`, `a` is expanded as
a series in the grading variables `Q`, `A`, `T` through `q = Q²`, `t = T² Q⁻²`, `a = A Q⁻²`,
with `(1 - q)⁻¹` expanded as the sum of all powers of `q`, and the coefficient of the monomial
with exponents `i`, `j`, `k` is taken. A trigraded module has graded rank `x` when the rank of
its part of degree `(i, j, k)` is this coefficient, for all `i`, `j`, `k`.

The expansion is the unique homomorphism of fields from `ℚ(q, t, a)` to the Hahn series with
rational coefficients and exponents in `ℤ³` that sends `q`, `t`, `a` to the monomials `Q²`,
`Q⁻² T²`, `Q⁻² A`.  Every Hahn series has a well-ordered set of exponents, so the image of
`(1 - q)⁻¹` is `1 + Q² + Q⁴ + ⋯`.  On the semiring `ℕ[q, t^{±1}, a, (1 - q)⁻¹]` all
coefficients are natural numbers.

See more: hogancamp-mellit-torus-link-homology p.8; hogancamp-mellit-torus-link-homology p.2
Convention: x is a rational function of the source's q, t, a (here X 0, X 1, X 2), which stand for Q², T²Q⁻², AQ⁻² by its (2.1); i, j, k are the exponents of Q, A, T; the expansion is in Hahn series ordered lexicographically by these exponents, so 1/(1 - q) = Σ qⁿ, and likewise outside the source's semiring.
-/
def expansionCoeff (x : FractionRing (MvPolynomial (Fin 3) ℚ)) (i j k : ℤ) : ℚ :=
  (expansion x).coeff (toLex (i, toLex (j, k)))

end HogancampMellit
