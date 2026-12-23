import Mathlib.NumberTheory.Bernoulli
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

universe u

open MvPolynomial

namespace PowerSeries

variable {Λ : Type u} [CommRing Λ]

/-- The total value `K(a) = 1 + K₁(a₁) + K₂(a₁, a₂) + ⋯` of a sequence of polynomials
`K_n(x₁, …, x_n)` on an element `a = 1 + a₁ + a₂ + ⋯` with leading term `1`, the grading being
recorded by the power series variable: `K(a) = Σ K_n(a₁, …, a_n) tⁿ` for `a = Σ a_i tⁱ`.

Original citation: Milnor, Stasheff, Characteristic Classes, §19.
See more: Wikipedia, Multiplicative sequence.
Catalogue: ht-def-multiplicative-sequence. -/
noncomputable def evalPolySeq {A : Type*} [CommRing A] [Algebra Λ A]
    (K : (n : ℕ) → MvPolynomial (Fin n) Λ) (a : PowerSeries A) : PowerSeries A :=
  mk fun n => MvPolynomial.aeval (fun i : Fin n => coeff ((i : ℕ) + 1) a) (K n)

end PowerSeries

/-- A *multiplicative sequence* with coefficients in `Λ`: polynomials `K_n(x₁, …, x_n)`, `K₀ = 1`,
`K_n` homogeneous of degree `n` when `x_i` has degree `i`, such that `K(ab) = K(a) K(b)` for all
elements `a, b` with leading term `1` of every commutative graded `Λ`-algebra (here: for all
power series `a, b` with constant coefficient `1` over every commutative `Λ`-algebra `A`).

Original citation: Milnor, Stasheff, Characteristic Classes, §19.
See more: Wikipedia, Multiplicative sequence.
Catalogue: ht-def-multiplicative-sequence. -/
structure MultiplicativeSequence (Λ : Type u) [CommRing Λ] where
  /-- The polynomial `K_n(x₁, …, x_n)`; `X i` stands for `x_{i+1}`. -/
  poly : (n : ℕ) → MvPolynomial (Fin n) Λ
  /-- `K₀ = 1`. -/
  poly_zero : poly 0 = 1
  /-- `K_n` is homogeneous of degree `n` when `x_i` has degree `i`. -/
  isWeightedHomogeneous : ∀ n, (poly n).IsWeightedHomogeneous (fun i : Fin n => (i : ℕ) + 1) n
  /-- `K(ab) = K(a) K(b)` for `a, b` with leading term `1`. -/
  evalPolySeq_mul : ∀ (A : Type u) [CommRing A] [Algebra Λ A] (a b : PowerSeries A),
    PowerSeries.constantCoeff a = 1 → PowerSeries.constantCoeff b = 1 →
    PowerSeries.evalPolySeq poly (a * b) =
      PowerSeries.evalPolySeq poly a * PowerSeries.evalPolySeq poly b

namespace PowerSeries

variable {Λ : Type u} [CommRing Λ]

/-- The *multiplicative sequence belonging to* `f(t) = 1 + λ₁ t + λ₂ t² + ⋯`: the unique
multiplicative sequence with `K(1 + t) = f(t)` (Hirzebruch's lemma), given by Milnor–Stasheff's
construction `K_n = Σ_{I ⊢ n} λ_I s_I(x₁, …, x_n)`, with `λ_I = λ_{i₁} ⋯ λ_{i_r}` for
`I = i₁, …, i_r` and `s_I` the polynomial with `s_I(e₁(t), …, e_n(t)) = Σ t^I`.

Original citation: Milnor, Stasheff, Characteristic Classes, §19.
See more: Wikipedia, Multiplicative sequence; Freed, Bordism: old and new, (7.60).
Catalogue: ht-def-multiplicative-sequence-belonging-to-f-t. -/
noncomputable def multiplicativeSequence (f : PowerSeries Λ) (n : ℕ) : MvPolynomial (Fin n) Λ :=
  (esymmAlgEquiv (Fin n) Λ (Fintype.card_fin n)).symm
    ⟨∑ μ : n.Partition, (μ.parts.map fun p => coeff p f).prod • msymm (Fin n) Λ μ,
      Subalgebra.sum_mem _ fun μ _ => Subalgebra.smul_mem _ (msymm_isSymmetric (Fin n) Λ μ) _⟩

end PowerSeries

namespace MvPolynomial

/-- The *Todd polynomials* `T_n(c₁, …, c_n)`: the multiplicative sequence with rational
coefficients belonging to `f(t) = t / (1 - e^{-t}) = t eᵗ / (eᵗ - 1) = Σ B'_k tᵏ / k!`
(Mathlib's `bernoulli'PowerSeries`, with `B'₁ = 1/2`).

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Wikipedia, Multiplicative sequence; Stacks Project, Tag 02UN; Bauer, Characteristic classes
in topology, geometry, and algebra.
Catalogue: ht-def-todd-polynomials. -/
noncomputable def toddPoly (n : ℕ) : MvPolynomial (Fin n) ℚ :=
  (bernoulli'PowerSeries ℚ).multiplicativeSequence n

/-- The *Hirzebruch L-polynomials* `L_n(p₁, …, p_n)`: the multiplicative sequence with rational
coefficients belonging to `f(t) = √t / tanh √t = Σ_k (-1)^{k-1} 2^{2k} B_k tᵏ / (2k)!`
(Milnor–Stasheff's `B_k > 0`), i.e. `Σ_k 2^{2k} bernoulli (2k) tᵏ / (2k)!` with Mathlib's signed
`bernoulli`: `1 + t/3 - t²/45 + ⋯`.

Original citation: Milnor, Stasheff, Characteristic Classes, §19.
See more: Ranicki, Algebraic and Geometric Surgery.
Catalogue: ht-def-hirzebruch-l-polynomials. -/
noncomputable def hirzebruchLPoly (n : ℕ) : MvPolynomial (Fin n) ℚ :=
  (PowerSeries.mk fun k => 2 ^ (2 * k) * bernoulli (2 * k) / (2 * k).factorial :
    PowerSeries ℚ).multiplicativeSequence n

end MvPolynomial
