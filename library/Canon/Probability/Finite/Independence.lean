import Canon.Probability.Finite.RandomVariable

open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {S : ι → Type*}

/-- The assignments to a family `{Xᵢ}_{i ∈ ι}` of random variables: the families of values
`{sᵢ}_{i ∈ ι}` with `sᵢ` in the image `Xᵢ(Ω)` for each `i`. The set is the product
`∏ᵢ Xᵢ(Ω)`. It contains families that no single outcome realises jointly. For an empty index
type it is the one-point set.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered,
prose (p. 225).
Catalogue: nt-def-assignment-to-a-family-of-random-variables. -/
def assignments (X : ∀ i, Ω → S i) : Set (∀ i, S i) :=
  Set.univ.pi fun i => Set.range (X i)

end ProbabilityTheory

namespace PMF

variable {Ω ι : Type*}

/-- The events `A` and `B` are independent under `P`: `P[A ∩ B] = P[A] P[B]`. No hypothesis on
`P[B]` is needed. An event of probability `0` or `1` is independent of every event.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.2, unnumbered
(p. 214).
Catalogue: nt-def-independent-events. -/
def IndepSet (P : PMF Ω) (A B : Set Ω) : Prop :=
  P.toOuterMeasure (A ∩ B) = P.toOuterMeasure A * P.toOuterMeasure B

/-- The family of events `{A_i}_{i ∈ ι}` is `k`-wise independent under `P`:
`P[⋂_{j ∈ J} A_j] = ∏_{j ∈ J} P[A_j]` for every finite `J ⊆ ι` with `|J| ≤ k`. This covers every
`J` of size at most `k`, not only size exactly `k`. For `k ≤ 1` every family is `k`-wise
independent.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.2, unnumbered
(p. 218).
Catalogue: nt-def-k-wise-independence. -/
def KWiseIndepSet (P : PMF Ω) (k : ℕ) (A : ι → Set Ω) : Prop :=
  ∀ J : Finset ι, J.card ≤ k →
    P.toOuterMeasure (⋂ j ∈ J, A j) = ∏ j ∈ J, P.toOuterMeasure (A j)

/-- The family of events `{A_i}_{i ∈ ι}` is mutually independent under `P`: it is `k`-wise
independent for every `k`. Equivalently, `P[⋂_{j ∈ J} A_j] = ∏_{j ∈ J} P[A_j]` for every
finite `J ⊆ ι`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.2, unnumbered
(p. 218).
Catalogue: nt-def-mutual-independence. -/
def iIndepSet (P : PMF Ω) (A : ι → Set Ω) : Prop :=
  ∀ k : ℕ, P.KWiseIndepSet k A

/-- The family of events `{A_i}_{i ∈ ι}` is pairwise independent under `P`: it is `2`-wise
independent. Equivalently, `A_i` and `A_j` are independent for all `i ≠ j`. No condition is
placed on a single `A_i`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.2, unnumbered
(p. 218).
Catalogue: nt-def-pairwise-independence. -/
def PairwiseIndepSet (P : PMF Ω) (A : ι → Set Ω) : Prop :=
  P.KWiseIndepSet 2 A

/-- The random variables `X : Ω → S` and `Y : Ω → T` are independent under `P`: for all `s` in
the image of `X` and all `t` in the image of `Y`, the events `X = s` and `Y = t` are
independent, `P[X = s ∧ Y = t] = P[X = s] P[Y = t]`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered,
prose (p. 224).
Catalogue: nt-def-independent-random-variables. -/
def IndepFun {S T : Type*} (P : PMF Ω) (X : Ω → S) (Y : Ω → T) : Prop :=
  ∀ s ∈ Set.range X, ∀ t ∈ Set.range Y, P.IndepSet (X ⁻¹' {s}) (Y ⁻¹' {t})

/-- The family of random variables `{Xᵢ}_{i ∈ ι}` is `k`-wise independent under `P`: for every
assignment `{sᵢ}` to the family, the family of events `{Xᵢ = sᵢ}_{i ∈ ι}` is `k`-wise
independent.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered,
prose (p. 225).
Catalogue: nt-def-k-wise-independence-2. -/
def KWiseIndepFun {S : ι → Type*} (P : PMF Ω) (k : ℕ) (X : ∀ i, Ω → S i) : Prop :=
  ∀ s ∈ ProbabilityTheory.assignments X, P.KWiseIndepSet k fun i => X i ⁻¹' {s i}

/-- The family of random variables `{Xᵢ}_{i ∈ ι}` is mutually independent under `P`: it is
`k`-wise independent for every `k`. Equivalently, for every assignment `{sᵢ}` and every finite
`J ⊆ ι`, `P[⋂_{j ∈ J} (X_j = s_j)] = ∏_{j ∈ J} P[X_j = s_j]` (Shoup's (8.13)).
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered,
prose, including displayed equation (8.13) (p. 225).
Catalogue: nt-def-mutual-independence-2. -/
def iIndepFun {S : ι → Type*} (P : PMF Ω) (X : ∀ i, Ω → S i) : Prop :=
  ∀ k : ℕ, P.KWiseIndepFun k X

/-- The family of random variables `{Xᵢ}_{i ∈ ι}` is pairwise independent under `P`: it is
`2`-wise independent. Equivalently, `Xᵢ` and `Xⱼ` are independent for all `i ≠ j`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered,
prose (p. 225).
Catalogue: nt-def-pairwise-independence-2. -/
def PairwiseIndepFun {S : ι → Type*} (P : PMF Ω) (X : ∀ i, Ω → S i) : Prop :=
  P.KWiseIndepFun 2 X

end PMF
