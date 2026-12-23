import Mathlib.Probability.Distributions.Uniform

open scoped ENNReal

noncomputable section

namespace PMF

variable {α β : Type*}

/-- The Bernoulli trial with success probability `p`: the distribution on the two outcomes
`true` (success) and `false` (failure) that gives `true` probability `p` and `false`
probability `q = 1 - p` (`unitInterval.symm p`). The sample space is `Bool`, and which outcome
is called success is a convention. The fair coin is `p = 1/2`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.1, Example 8.3.
Catalogue: nt-def-bernoulli-trial. -/
def bernoulliTrial (p : unitInterval) : PMF Bool :=
  ofFintype
    (fun b => cond b (unitInterval.toNNReal p : ℝ≥0∞)
      (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞))
    (by
      simp only [Fintype.sum_bool, cond_true, cond_false]
      exact_mod_cast unitInterval.toNNReal_add_toNNReal_symm p)

/-- The product distribution `P₁ P₂` of distributions `P₁` on `Ω₁` and `P₂` on `Ω₂`: the
distribution on `Ω₁ × Ω₂` given by `(ω₁, ω₂) ↦ P₁ ω₁ · P₂ ω₂`. It models two separate,
unrelated experiments run as one combined experiment.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.1, unnumbered
(p. 211, two-distribution case; generalized p. 212).
Catalogue: nt-con-product-distribution-product-probability-space. -/
def prod [Fintype α] [Fintype β] (p : PMF α) (q : PMF β) : PMF (α × β) :=
  ofFintype (fun x => p x.1 * q x.2) (by
    have hp : ∑ a, p a = 1 := by rw [← tsum_fintype (L := .unconditional _)]; exact p.tsum_coe
    have hq : ∑ b, q b = 1 := by rw [← tsum_fintype (L := .unconditional _)]; exact q.tsum_coe
    simp only [Fintype.sum_prod_type]
    rw [← Fintype.sum_mul_sum, hp, hq, one_mul])

/-- The product distribution `P₁ ⋯ Pₙ` of finitely many distributions `Pᵢ` on `Ωᵢ`: the
distribution on `∏ᵢ Ωᵢ` given by `(ωᵢ)ᵢ ↦ ∏ᵢ Pᵢ ωᵢ`. The index is any finite type (Shoup:
`i = 1, …, n`, i.e. `Fin n`). When all the `Pᵢ` equal one `P`, this is Shoup's power `P^n`,
`pi fun _ : Fin n => P`. With an empty index it is the point mass on the one-point space.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.1, unnumbered
(p. 211, two-distribution case; generalized p. 212).
Catalogue: nt-con-product-distribution-product-probability-space. -/
def pi {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (P : ∀ i, PMF (Ω i)) : PMF (∀ i, Ω i) :=
  letI := Classical.decEq ι
  ofFintype (fun ω => ∏ i, P i (ω i)) (by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => by
      rw [← tsum_fintype (L := .unconditional _)]; exact (P i).tsum_coe)

/-- Essential equality of probability distributions `P` on `Ω` and `P'` on `Ω'`: the
restriction of `P` to its support agrees with the restriction of `P'` to its support. Both
sample spaces are subsets of an ambient type `α`, which is where their points can be compared.
The condition says that the supports are the same subset of `α`, and that `P ω = P' ω'`
whenever `ω` is in the support of `P` and `ω' ∈ Ω'` is the same point of `α`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.1, unnumbered
(p. 212).
Catalogue: nt-def-essentially-equal-probability-distributions. -/
def EssentiallyEqual {Ω Ω' : Set α} (P : PMF Ω) (P' : PMF Ω') : Prop :=
  Subtype.val '' P.support = Subtype.val '' P'.support ∧
    ∀ (ω : Ω) (ω' : Ω'), (ω : α) = ω' → ω ∈ P.support → P ω = P' ω'

/-- The conditional probability of `A` given `B`, `P[A | B] = P[A ∩ B] / P[B]`. This is the
probability of `A` under the conditional distribution `P.filter B` (Shoup's
`∑_{ω ∈ A} P(ω | B)`). Shoup defines it only when `P[B] ≠ 0`; here the value for `P[B] = 0` is
`0`, as for Mathlib's conditional measure `ProbabilityTheory.cond`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.2, unnumbered.
Catalogue: nt-def-conditional-probability. -/
def condProb (P : PMF α) (A B : Set α) : ℝ≥0∞ :=
  P.toOuterMeasure (A ∩ B) / P.toOuterMeasure B

end PMF
