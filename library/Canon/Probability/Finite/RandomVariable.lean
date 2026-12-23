import Canon.Probability.Finite.Basic

open scoped ENNReal

noncomputable section

namespace PMF

variable {α β γ : Type*}

/-- The random variables `X` on `(α, P)` and `Y` on `(β, Q)`, with values in the same set `γ`,
have essentially equal distributions: `P[X = s] = Q[Y = s]` for every `s ∈ γ`. The images of
`X` and `Y` may differ, by values taken only with probability zero. The two random variables
may live on different probability spaces, and the probabilities are compared in `ℝ≥0∞`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered
(p. 222).
Catalogue: nt-def-essentially-equal-distributions-of-random-variables. -/
def IdentDistrib (P : PMF α) (X : α → γ) (Q : PMF β) (Y : β → γ) : Prop :=
  ∀ s : γ, P.toOuterMeasure (X ⁻¹' {s}) = Q.toOuterMeasure (Y ⁻¹' {s})

/-- The random variable `X` on `(α, P)` is uniformly distributed over the finite set
`s ⊆ β`: its distribution `P.map X` is the uniform distribution on `s`, which gives each point
of `s` probability `1/|s|` and every other point probability `0`. Shoup takes `s` to be the
image `X(α)`. Here `s` is any finite subset of the codomain, as in Mathlib's
`MeasureTheory.pdf.IsUniform`. No random variable is uniformly distributed over `∅`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered
(p. 222).
Catalogue: nt-def-uniformly-distributed-random-variable. -/
def IsUniform (P : PMF α) (X : α → β) (s : Finset β) : Prop :=
  ∃ hs : s.Nonempty, P.map X = uniformOfFinset s hs

/-- The binomial distribution with `n` repetitions and success probability `p`: the
distribution of the number of successes among `n` independent Bernoulli trials, each with
success probability `p`. The sample space of the trials is `Fin n → Bool`, with the product
distribution `PMF.pi fun _ => bernoulliTrial p`. The number of successes of `ω` is the number
of `i` with `ω i = true`. The result is a distribution on `ℕ` supported in `{0, …, n}`, giving
`k` probability `C(n, k) p^k q^{n-k}` with `q = 1 - p`. The degenerate cases `n = 0`
(the point mass at `0`) and `p ∈ {0, 1}` are allowed.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered,
prose (p. 223).
Catalogue: nt-def-binomial-distribution. -/
def binomialDist (n : ℕ) (p : unitInterval) : PMF ℕ :=
  (PMF.pi fun _ : Fin n => bernoulliTrial p).map fun ω => (Finset.univ.filter (ω · = true)).card

/-- The conditional distribution `P_{X|B}` of the random variable `X` on `(α, P)` given the
event `B`. It is the distribution of `X` under the conditional distribution `P(· | B)`
(`PMF.filter`), so its value at `s` is `P[X = s | B]`. The hypothesis `h` says that `B`
meets the support of `P`, which is Shoup's `P[B] ≠ 0`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered,
prose (p. 224).
Catalogue: nt-def-conditional-distribution. -/
def condDistrib (P : PMF α) (B : Set α) (h : ∃ a ∈ B, a ∈ P.support) (X : α → β) : PMF β :=
  (P.filter B h).map X

end PMF
